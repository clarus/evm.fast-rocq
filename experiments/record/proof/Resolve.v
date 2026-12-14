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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Quiet Rate Static SliceScan AuditCode TableCost.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition run : {b:N | Meter.finite (routine guestFn__resolve_step) b}.
Proof.
 eexists. cbn [routine guestFn__resolve_step body].
 do 2 apply Quiet.dec. eapply Quiet.seq;[|Rate.derive lower_ok].
 apply Quiet.exact_cost. eapply MeterCall.caught with (b:=4292484194154);
 [apply lower_ok;vm_compute;reflexivity|Static.derive sliced_ok].
Defined.
Definition fee := Eval vm_compute in proj1_sig run.
Theorem cost : child blank (strlit "_resolve_step") fee.
Proof.
 eapply Meter.assign;[exact code__resolve_step|].
 assert (B:proj1_sig run=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig run).
Qed.
Eval vm_compute in fee.
