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
From Candidate Require Import InputCopy.
Definition outBody :=
 match routine guestFn_output_write with
 | Dec _ _ _ (Seq (While _ p) _) => p | _ => Skip end.
Example output_installed : FLOOKUP installed (strlit "output_write") = binding guestFn_output_write.
Proof. exact (eq_refl (binding guestFn_output_write) <: FLOOKUP installed (strlit "output_write") = binding guestFn_output_write). Qed.
Section Costing.
Context {F : Type}.
Lemma free_output env : @Cost F env outBody 0.
Proof. change (@Cost F env outBody (0+0)). apply compose;apply zero_cost;exact I. Qed.
Lemma output_test (s:state 64 F) :
 grouped remains outBody s =
 Some ((match FLOOKUP (locals s) lim with
   Some (Val (Word w)) => w2n w | _ => last end) - number ix s).
Proof. reflexivity. Qed.
Lemma output_loop env n :
 @Under F lim n env (While remains outBody) n.
Proof.
 intros s H T. unfold number in T.
 destruct (FLOOKUP (locals s) lim) as [[[w]| | ]|] eqn:V.
 2,3,4: rewrite evaluate_unfold;cbn [evaluate_body remains eval];rewrite V;
    destruct (FLOOKUP (locals s) ix) as [[[z]| | ]|];cbn [snd];try lia.
 pose proof (counted _ _ remains _ _ grouped_sound (free_output env) s) as K.
 rewrite output_test,V in K. specialize (K _ H eq_refl);lia.
Qed.
Theorem write_linear n : @Under F lim n installed (routine guestFn_output_write) n.
Proof.
 cbn [routine guestFn_output_write body].
 apply under_dec;[discriminate|]. rewrite <- (N.add_0_r n) at 2.
 apply after;[apply output_loop|apply zero_cost;exact I].
Qed.
End Costing.
