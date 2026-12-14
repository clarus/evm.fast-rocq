From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import MotionProof BufferCost DynCost InferPrice PhaseTable ParseCost.
From Candidate Require Import LogicShell KeccakInit.
From Candidate Require Import MainCost PrefixCost.
(* Observe the direct children of the current function including the
   continuation of a DecCall. A selected Call charges its own handler too. *)
Definition Focus := funname -> bool.
Definition piece (focus:Focus) f before after := if focus f then before-after else 0.
Definition handling (t:Table) k f xs :=
 match k with
 | Some (_,Some (_,(_,q))) => joinCost N.add (enter (t f)) (predict t q)
 | _ => predict t (Call k f xs) end.
Fixpoint residual (focus:Focus) (t:Table) (p:prog 64) : option N :=
 match p with
 | Seq l r => joinCost N.add (residual focus t l) (residual focus t r)
 | If _ l r => joinCost N.max (residual focus t l) (residual focus t r)
 | Dec _ _ _ a => residual focus t a
 | DecCall _ _ f _ a =>
    joinCost N.add (if focus f then Some 0 else enter (t f)) (residual focus t a)
 | Call k f xs => if focus f then Some 0 else handling t k f xs
 | _ => predict t p end.
Section Observer.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Fixpoint observe (focus:Focus) p s : N :=
 let child := observe focus in
 match p with
 | Seq l r => child l s + match evaluate (l,s) with (None,u) => child r u | _ => 0 end
 | If e l r => match eval s e with
     Some (Val (Word w)) => if negb (bool_decide (w=n2w 0)) then child l s else child r s
     | _ => 0 end
 | Dec x sh e q => match eval s e with
    Some v => if bool_decide (sh=shape_of v) then child q (set_var x v s) else 0 | _ => 0 end
 | Call k f xs => piece focus f (clock s) (clock (snd (evaluate (p,s))))
 | DecCall x sh f xs q =>
   match OPT_MMAP (eval s) xs with
   | Some args =>
    match lookup_code (code s) f args with
    | Some (a,(loc,ret)) =>
       if clock s=?0 then 0 else
       let '(r,u):= evaluate (a,set_locals loc (dec_clock s)) in
       piece focus f (clock s) (clock u) +
       match r with Some (panSem.Return v) =>
         if andb (bool_decide (shape_of v=sh)) (bool_decide (shape_of v=ret))
         then child q (set_var x v (set_locals (locals s) u)) else 0
       | _ => 0 end
    | _ => 0 end
   | _ => 0 end
 | _ => 0 end.
Definition bill focus p b :=
 forall s, code s=installed ->
 clock s <= b+observe focus p s+clock (snd (evaluate (p,s))).
Local Opaque installed.
Lemma handler t b x ret id q f xs n :
 @Sound F installed t -> t f = Some b ->
 @Cost F installed q n ->
 @Cost F installed (Call (Some (ret,Some (id,(x,q)))) f xs) (1+b+n).
Proof.
 intros S A Q s C. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (OPT_MMAP _ _) as [args|];[|cbn [snd];lia].
 destruct (lookup_code _ _ _) as [[p [loc sh]]|] eqn:G;[|cbn [snd];lia].
 destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
 rewrite fix_clock_evaluate. pose proof (lookup_charge _ _ _ _ _ _ _ _ _ S A C G) as B.
 destruct (evaluate (p,_)) as [[[| | | |v|i v| ]|] u] eqn:T;cbn [snd] in B;
  try (cbn [snd clock set_locals empty_locals];lia).
 - destruct (negb _);[cbn [snd];lia|].
   destruct ret as [[k y]|];[destruct (is_valid_value _ _ _ _)|];
     cbn [snd clock set_locals];try rewrite kvar_clock;cbn [clock set_locals];lia.
 - destruct (bool_decide _);[|cbn [snd clock set_locals empty_locals];lia].
   destruct (FLOOKUP _ _);[|cbn [snd];lia].
   destruct (_ && _)%bool;[|cbn [snd];lia].
   specialize (Q (set_var x v (set_locals (locals s) u)) (same_code _ _ _ _ _ T C)).
   cbn [clock set_var set_locals] in Q;lia.
Qed.
Lemma priced_call t k f xs b :
 @Sound F installed t -> handling t k f xs=Some b ->
 @Cost F installed (Call k f xs) b.
Proof.
 intros S H. destruct k as [[ret [[id [x q]]|]]|].
 - cbn [handling] in H. destruct (t f) as [a|] eqn:G;destruct (predict t q) as [n|] eqn:D;
     try discriminate H. injection H as H;subst.
   exact (handler _ _ _ _ _ _ _ _ _ S G (predict_sound _ S _ _ D)).
 - exact (predict_sound _ S _ _ H).
 - exact (predict_sound _ S _ _ H).
Qed.
End Observer.
