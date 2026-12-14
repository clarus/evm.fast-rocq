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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Progressive HeaderRange DigitBounds DigitWindow Affine Access Reverse Static SliceScan Iteration Digit Quotient Trial Correction MoreCode Contract.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma pair e y xs a x z q b :
 bound q b -> bound
 (Seq (trial e y xs) (Dec again One (lit 1)
 (Seq (While reduce (adjust a x z)) q))) (33+(radix+b)).
Proof.
 intros A. apply Under.start.
 eapply (sequence _ (small qhat max32)).
 - intros s P _;exact (pay _ _ _ _ _ (Trial.choose _ _ _ _ P)).
 - intros s t P _ E. exact (proj2 (Trial.choose s e y xs P _ _ E)).
 - eapply (define_under _ (small qhat max32));[intros;apply HeaderRange.fresh;[discriminate|assumption]|].
   eapply (sequence _ (fun _=>True));[|auto|apply forget;exact A].
   exact (Correction.limited max32 a x z).
Qed.
Ltac all_cost :=
 first [Static.derive sliced_ok|eapply pair;Static.derive sliced_ok|
 lazymatch goal with
 | |- bound (Seq _ _) _ => eapply Mapped.chain;[all_cost|all_cost]
 | |- bound (Dec _ _ _ _) _ => apply Mapped.bind;all_cost
 | |- bound (DecCall _ _ _ _ _) _ => eapply Charge.after with (b:=0);
    [apply sliced_ok;vm_compute;reflexivity|all_cost]
 | |- bound (While _ _) _ =>
    first [eapply Reverse.init_loop;
      [apply Access.prefix,word_write;intros ? ?;apply Iteration.operator|
       reflexivity|reflexivity|Static.derive sliced_ok]|
     eapply ordinary_loop;[reflexivity|all_cost]]
 end].
Definition general : {b:N | callee (strlit "divmnu") b}.
Proof.
 eexists;eapply as_callee;[exact code_divmnu|]. cbn [routine guestFn_divmnu body]. all_cost.
Defined.
Definition fee := Eval vm_compute in (proj1_sig general).
Theorem cost : callee (strlit "divmnu") fee.
Proof.
 assert (B:proj1_sig general=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B. exact (proj2_sig general).
Qed.
Theorem wide : callee (strlit "bn_divmnu") fee.
Proof.
 eapply as_callee;[exact code_bn_divmnu|]. cbn [routine guestFn_bn_divmnu body].
 eapply relax;[all_cost|reflexivity].
Qed.
Eval vm_compute in fee.
