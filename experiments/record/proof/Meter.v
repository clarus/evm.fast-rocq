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
From Candidate.Round Require Import Mapped Charge.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Definition Sample := prog 64 -> VM -> N.
Record Policy := policy {calls:funname -> Sample; repeats:Sample}.
Definition none : Sample := fun _ _=>0.
Definition dropped : Sample := fun p s=>clock s-clock (snd (evaluate (p,s))).
Definition blank := policy (fun _=>none) none.
Definition entry s loc := set_locals loc (dec_clock s).
Definition later s x z u := set_var x z (set_locals (locals s) u).
Implicit Types (D:Policy).
Definition probe D f xs s :=
 match OPT_MMAP (eval s) xs with
 | Some args=> match lookup_code (code s) f args with
  | Some (a,(loc,ret))=>if clock s=?0 then 0 else calls D f a (entry s loc)
  | _=>0 end
 | _=>0 end.
Fixpoint inspect D p s : N :=
 match p with
 | Seq l r=>inspect D l s+match evaluate (l,s) with (None,u)=>inspect D r u | _=>0 end
 | If e l r=>match eval s e with
  | Some (Val (Word w))=> if negb (bool_decide (w=n2w 0)) then inspect D l s else inspect D r s
  | _=>0 end
 | Dec x sh e q=>match eval s e with
  | Some v=>if bool_decide (sh=shape_of v) then inspect D q (set_var x v s) else 0
  | _=>0 end
 | While _ _=>repeats D p s
 | Call _ f xs=>probe D f xs s
 | DecCall x sh f xs q=>match OPT_MMAP (eval s) xs with
  | Some args=>match lookup_code (code s) f args with
   | Some (a,(loc,ret))=>if clock s=?0 then 0 else
        calls D f a (entry s loc) +
        match evaluate (a,entry s loc) with
        | (Some (panSem.Return z),u)=>
           if andb (bool_decide (shape_of z=sh)) (bool_decide (shape_of z=ret))
           then inspect D q (later s x z u) else 0
        | _=>0 end
   | _=>0 end
  | _=>0 end
 | _=>0 end.
Definition covers (sample:Sample) p b :=
 forall s r t,proper s -> evaluate (p,s)=(r,t) -> r<>Some panSem.TimeOut ->
 clock s<=b+sample p s+clock t.
Definition cost D := covers (inspect D).
Definition finite p b := covers none p b.
Definition child D f b :=
 forall (args:list (v 64)) p loc ret,
 lookup_code installed f args=Some (p,(loc,ret)) -> covers (calls D f) p b.
Definition valid D (m:Table) := forall f b,m f=Some b->child D f b.
Lemma promote A p b : bound p b -> covers A p b.
Proof.
 intros P s r t C E R. specialize (P s C);rewrite E in P;cbn [snd] in P;lia.
Qed.
Lemma widen A p a b : covers A p a -> a<=b -> covers A p b.
Proof. intros H L s r t P E R;specialize (H s r t P E R);lia. Qed.
Lemma include D f b : callee f b -> child D f b.
Proof. intros A args p loc ret L;apply promote;exact (A _ _ _ _ L). Qed.
Lemma existing D m : menu m -> valid D m.
Proof. intros A f b B;apply include;exact (A _ _ B). Qed.
Lemma insert D m f b : valid D m -> child D f b -> valid D (freshPrice m f b).
Proof.
 intros H K g a. unfold freshPrice. destruct (decide _);[subst g|apply H].
 intros E;injection E as E;subst;exact K.
Qed.
Lemma assign D f fn b : FLOOKUP installed f=binding fn ->
 covers (calls D f) (routine fn) b -> child D f b.
Proof.
 destruct fn;try (intros E _ args p loc ret L;unfold lookup_code in L;rewrite E in L;discriminate L).
 intros E H args p loc ret L. unfold lookup_code in L. rewrite E in L.
 unfold binding in L. destruct (_ && _)%bool in L;[|discriminate].
 injection L as A B C. subst. exact H.
Qed.
Lemma seq D p q a b : cost D p a -> cost D q b -> cost D (Seq p q) (a+b).
Proof.
 intros A B s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. cbn [inspect].
 destruct (evaluate (p,s)) as [[z|] u] eqn:G.
 - injection E as Z U;subst. specialize (A _ _ _ C G R);lia.
 - specialize (A _ _ _ C G ltac:(discriminate)).
   specialize (B _ _ _ (proper_end _ _ _ _ G C) E R);lia.
Qed.
Lemma dec D x sh e p b : cost D p b -> cost D (Dec x sh e p) b.
Proof.
 intros A s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E. cbn [inspect].
 destruct (eval s e) as [v|];[|injection E as U V;subst;lia].
 destruct (bool_decide _);[|injection E as U V;subst;lia].
 destruct (evaluate (p,_)) as [z u] eqn:G. injection E as L U;subst r t.
 exact (A (set_var x v s) _ _ C G R).
Qed.
Lemma branch D e p q a b : cost D p a -> cost D q b -> cost D (If e p q) (N.max a b).
Proof.
 intros A B s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E. cbn [inspect].
 destruct (eval s e) as [[[z]| | ]|];try (injection E as U V;subst;lia).
 destruct (negb _);[specialize (A _ _ _ C E R)|specialize (B _ _ _ C E R)];lia.
Qed.
Lemma charge_loop D e p : repeats D=dropped -> cost D (While e p) 0.
Proof.
 intros H s r t C E R;cbn [inspect];rewrite H;unfold dropped;rewrite E;cbn [snd];lia.
Qed.
