From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words alignment.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From InitE.Guest Require Import Ast HostMemory GasLimit.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Guest CertificateTable Events Body Guard Witness Scalar Counter Frame Caps.
From Candidate Require Import Loops Motion MotionProof ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import Tight.
Open Scope hol_string_scope.
Open Scope N_scope.
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Stream.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Implicit Types (D:Policy) (m:Table).
(* The policy may prepay loop entries when it supplies an actual rank.
   The residual counts unpaid iterations and all unpaid nested work. *)
Record Scheme := scheme {
   turns:exp 64 -> prog 64 -> N -> option N;
   evidence:forall e p b n, turns e p b=Some n -> exists R,rank e p R n }.
Definition observe_all := scheme (fun _ _ _=>None) (fun _ _ _ _ H=>ltac:(discriminate H)).
Definition by_counter (limit:N->bool) e p b :=
 match plan e p with
 | Some _=> if limit (last*(1+b)) then Some last else None
 | None=> None end.
Definition capped (limit:N->bool) : Scheme.
Proof.
 refine (scheme (by_counter limit) _). intros e p b n H.
 unfold by_counter in H. destruct (plan e p) as [c|] eqn:C;[|discriminate H].
 destruct (limit _);[|discriminate H]. injection H as H;subst.
 exists (credit c p). split;[intros;apply credit_cap|intros s _;apply certified,C].
Defined.
Definition all_counters := capped (fun _=>true).
Section Pricing.
Variable rule:Scheme.
Definition reserve e p b := match turns rule e p b with
 | Some n=>n*(1+b) | None=>0 end.

Fixpoint fee m p : option N :=
 match p with
 | Seq l r=>joinCost N.add (fee m l) (fee m r)
 | If _ l r=>joinCost N.max (fee m l) (fee m r)
 | Dec _ _ _ a=>fee m a
 | DecCall _ _ f _ a =>joinCost N.add (enter (m f)) (fee m a)
 | Call (Some (_,Some (_,(_,q)))) f _=>joinCost N.add (enter (m f)) (fee m q)
 | Call _ f _=>enter (m f)
 | While e q=>match fee m q with Some b=>Some (reserve e q b)|None=>None end
 | Tick=>Some 1
 | _=>Some 0 end.
Definition weight m e p := match fee m p with
 | Some b=>match turns rule e p b with Some _=>0 | None=>1+b end
 | None=>0 end.
Fixpoint visits m D p s : N :=
 match p with
 | Seq l r=>visits m D l s+match evaluate (l,s) with (None,u)=>visits m D r u | _=>0 end
 | If e l r=>match eval s e with
  | Some (Val (Word w))=> if negb (bool_decide (w=n2w 0)) then visits m D l s else visits m D r s
  | _=>0 end
 | Dec x sh e q=>match eval s e with
  | Some v=>if bool_decide (sh=shape_of v) then visits m D q (set_var x v s) else 0
  | _=>0 end
 | While e q=>total (fun _ t=>weight m e q+visits m D q t) p s
 | Call (Some (_,Some (id,(x,q)))) f xs=>
   match OPT_MMAP (eval s) xs with
   | Some args=> match lookup_code (code s) f args with
     | Some (a,(loc,ret))=>if clock s=?0 then 0 else
        calls D f a (entry s loc) +
        match evaluate (a,entry s loc) with
        | (Some (panSem.Exception eid v),u)=>
           if bool_decide (eid=id) then
             match FLOOKUP (eshapes s) eid with
             | Some sh=>if andb (bool_decide (shape_of v=sh)) (is_valid_value s Local x v)
                then visits m D q (later s x v u) else 0
             | _=>0 end
           else 0
        | _=>0 end
     | _=>0 end
   | _=>0 end
 | Call _ f xs=>probe D f xs s
 | DecCall x sh f xs q=>match OPT_MMAP (eval s) xs with
  | Some args=>match lookup_code (code s) f args with
   | Some (a,(loc,ret))=>if clock s=?0 then 0 else
        calls D f a (entry s loc) +
        match evaluate (a,entry s loc) with
        | (Some (panSem.Return z),u)=>
           if andb (bool_decide (shape_of z=sh)) (bool_decide (shape_of z=ret))
           then visits m D q (later s x z u) else 0
        | _=>0 end
   | _=>0 end
  | _=>0 end
 | _=>0 end.
Definition accounted m D := covers (visits m D).
Lemma loop m D e p b : fee m p=Some b -> accounted m D p b ->
 accounted m D (While e p) (reserve e p b).
Proof.
 intros F B. unfold accounted,covers.
 change (covers (total (fun _ t=>weight m e p+visits m D p t)) (While e p) (reserve e p b)).
 unfold weight,reserve. rewrite F.
 destruct (turns rule e p b) as [n|] eqn:A.
 - destruct (evidence rule _ _ _ _ A) as [R [U V]].
   eapply (adds _ _ _ (fun s=>R s*(1+b)));[intros;apply N.mul_le_mono_r,U;assumption|].
   intros s C G r t E K. destruct (V s C G) as [P J].
   specialize (B (dec_clock s) _ _ C E K). cbn [dec_clock clock set_clock] in B.
   destruct (onward r) eqn:Y;[specialize (J r t E ltac:(destruct r as [[]|];try discriminate Y;exact I))|];nia.
 - apply (adds _ _ _ (fun _=>0));[intros;lia|].
 intros s C G r t E K. specialize (B (dec_clock s) _ _ C E K).
 cbn [dec_clock clock set_clock] in B. destruct (onward r);lia.
Qed.
Lemma seq m D p q a b : accounted m D p a -> accounted m D q b -> accounted m D (Seq p q) (a+b).
Proof.
 intros A B s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. cbn [visits].
 destruct (evaluate (p,s)) as [[z|] u] eqn:G.
 - injection E as Z U;subst. specialize (A _ _ _ C G R);lia.
 - specialize (A _ _ _ C G ltac:(discriminate)).
   specialize (B _ _ _ (proper_end _ _ _ _ G C) E R);lia.
Qed.
Lemma dec m D x sh e p b : accounted m D p b -> accounted m D (Dec x sh e p) b.
Proof.
 intros A s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E. cbn [visits].
 destruct (eval s e) as [v|];[|injection E as U V;subst;lia].
 destruct (bool_decide _);[|injection E as U V;subst;lia].
 destruct (evaluate (p,_)) as [z u] eqn:G. injection E as L U;subst r t.
 exact (A (set_var x v s) _ _ C G R).
Qed.
Lemma branch m D e p q a b : accounted m D p a -> accounted m D q b -> accounted m D (If e p q) (N.max a b).
Proof.
 intros A B s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E. cbn [visits].
 destruct (eval s e) as [[[z]| | ]|];try (injection E as U V;subst;lia).
 destruct (negb _);[specialize (A _ _ _ C E R)|specialize (B _ _ _ C E R)];lia.
Qed.
End Pricing.
