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
From Candidate.Round Require Import Mapped Charge Progress WordData Under HeaderRange DigitBounds DigitWindow DigitPrice AtCall DigitLength DivideCode DigitCall DigitBatch Static SliceScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition rate := 1+0+(0+(66+(1+(1+DigitBatch.bill+1)))).
Theorem divmod : callee (strlit "u256_divmod") rate.
Proof.
 eapply as_callee;[exact code_u256_divmod|]. cbn [routine guestFn_u256_divmod body].
 unfold rate. eapply relax;[|].
 - eapply Mapped.chain;[Static.derive sliced_ok|].
   eapply Charge.after with (b:=0);[apply sliced_ok;vm_compute;reflexivity|].
   do 2 (eapply Mapped.chain;[Static.derive sliced_ok|]).
   apply Mapped.bind. eapply Mapped.chain;[Static.derive sliced_ok|].
   apply Under.start. eapply AtCall.priced;[apply DigitBatch.eight|Static.derive sliced_ok].
 - reflexivity.
Qed.
Definition price := 1+rate.
Theorem division : callee (strlit "u256_div") price.
Proof.
 eapply as_callee;[exact code_u256_div|]. cbn [routine guestFn_u256_div body].
 unfold price. eapply relax;[eapply Charge.after;[exact divmod|apply leaf;exact I]|reflexivity].
Qed.
Definition math := freshPrice (freshPrice sliced (strlit "u256_divmod") rate)
 (strlit "u256_div") price.
Lemma math_ok : menu math.
Proof. unfold math. apply Charge.insert;[apply Charge.insert;[exact sliced_ok|exact divmod]|exact division]. Qed.
Eval vm_compute in price.
