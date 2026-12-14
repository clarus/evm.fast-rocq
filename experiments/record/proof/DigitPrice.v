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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Progressive HeaderRange DigitBounds DigitWindow Affine Access Reverse Static SliceScan Iteration Digit Quotient Trial Correction.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma selected e y xs a x z l q b :
 under (small lim l) q b ->
 under (small lim l)
 (Seq (If e
 (Seq (Assign Local qhat (lit max32)) (Assign Local rhat y))
 (DecCall qr (Comb [One;One]) Quotient.name xs
 (Seq (Assign Local qhat (RField 0 (ref qr))) (Assign Local rhat (RField 1 (ref qr))))))
 (Dec again One (lit 1) (Seq (While reduce (adjust a x z)) q))) (33+(radix+b)).
Proof. apply Trial.pair. Qed.
Ltac local_price :=
 first [eapply Trial.pair;local_price|
 lazymatch goal with
 | |- under _ (While _ _) _ =>
    eapply rising;[reflexivity|reflexivity|Static.derive sliced_ok]
 | |- under _ (If _ _ _) _ => eapply alternative;[local_price|local_price]
 | |- under _ (Dec _ _ _ _) _ => apply small_dec;[discriminate|local_price]
 | |- under _ (Seq _ _) _ => eapply small_seq;[reflexivity|local_price|local_price]
 | _ => apply forget;Static.derive sliced_ok
 end].
Ltac initialise :=
 apply forget;eapply Reverse.init_loop;
 [apply Access.prefix,word_write;intros ? ?;apply Iteration.operator|
  reflexivity|reflexivity|Static.derive sliced_ok].
Ltac full_price :=
 lazymatch goal with
 | |- under _ (Seq (Assign Local (strlit "j") _) (Seq (While (Cmp Lower (panLang.Const _) _) _) _)) _ =>
   eapply main_loop;[first [apply short|apply long]|reflexivity|reflexivity|reflexivity|
    first [apply forget;Static.derive sliced_ok|local_price]|full_price]
 | |- under _ (Seq _ _) _ => eapply sized_seq;[reflexivity|reflexivity|full_price|full_price]
 | |- under _ (Dec _ _ _ _) _ => apply sized_dec;[discriminate|discriminate|full_price]
 | |- under _ (DecCall _ _ _ _ _) _ =>
   eapply sized_call with (a:=0);[discriminate|discriminate|apply sliced_ok;vm_compute;reflexivity|full_price]
 | |- under _ (While _ _) _ =>
    first [initialise|eapply last_loop;[first [left;reflexivity|right;reflexivity]|
           reflexivity|reflexivity|Static.derive sliced_ok]]
 | |- under _ (If _ _ _) _ =>eapply alternative;[full_price|full_price]
 | _ => apply forget;Static.derive sliced_ok
 end.
Definition ticks l := l*34+1+slots 8+slots 8+(l+1)*(1+33+radix+l+l)+l+l.
Theorem short_div l : under (sizes l) (routine guestFn_divmnu) (ticks l).
Proof.
 cbn [routine guestFn_divmnu body]. eapply DigitWindow.widen;[full_price|].
 unfold ticks. rewrite ?N.max_0_r,?N.max_0_l;nia.
Qed.
Theorem wide_div l : under (sizes l) (routine guestFn_bn_divmnu) (ticks l).
Proof.
 cbn [routine guestFn_bn_divmnu body]. eapply DigitWindow.widen;[full_price|].
 unfold ticks. rewrite ?N.max_0_r,?N.max_0_l;nia.
Qed.
Eval vm_compute in (ticks 8).
