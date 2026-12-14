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
From Candidate.Round Require Import Mapped Charge Meter MeterCall Invoice Attach CheckCode Bindings.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy).
Definition stage0 D := D.
Theorem rule0 D b : cost D (routine guestFn_run_attempt) b -> cost (stage0 D) (routine guestFn_run_attempt) (0+b).
Proof. auto. Qed.
Definition stage1 D := above (stage0 D) (strlit "run_attempt").
Theorem rule1 D b : cost D (routine guestFn_run_attempt) b ->
 cost (stage1 D) (routine guestFn_attempt_l1) (1+b).
Proof.
 intros A. cbn [routine guestFn_attempt_l1 body].
 replace (1+b) with (1+(0+b)+0+0) by lia.
 apply Meter.dec. apply Meter.seq;[|apply promote,leaf;exact I].
 apply MeterCall.caught;[exact (propagate (stage0 D) _ none _ _ code_run_attempt (rule0 D b A))|].
 apply (Mapped.chain _ _ 0 0);apply leaf;exact I.
Qed.
Definition stage2 D := above (stage1 D) (strlit "attempt_l1").
Theorem rule2 D b : cost D (routine guestFn_run_attempt) b ->
 cost (stage2 D) (routine guestFn_attempt_l2) (2+b).
Proof.
 intros A. cbn [routine guestFn_attempt_l2 body].
 replace (2+b) with (1+(1+b)+0+0) by lia.
 apply Meter.dec. apply Meter.seq;[|apply promote,leaf;exact I].
 apply MeterCall.caught;[exact (propagate (stage1 D) _ none _ _ code_attempt_l1 (rule1 D b A))|].
 apply (Mapped.chain _ _ 0 0);apply leaf;exact I.
Qed.
Definition stage3 D := above (stage2 D) (strlit "attempt_l2").
Theorem rule3 D b : cost D (routine guestFn_run_attempt) b ->
 cost (stage3 D) (routine guestFn_attempt_l3) (3+b).
Proof.
 intros A. cbn [routine guestFn_attempt_l3 body].
 replace (3+b) with (1+(2+b)+0+0) by lia.
 apply Meter.dec. apply Meter.seq;[|apply promote,leaf;exact I].
 apply MeterCall.caught;[exact (propagate (stage2 D) _ none _ _ code_attempt_l2 (rule2 D b A))|].
 apply (Mapped.chain _ _ 0 0);apply leaf;exact I.
Qed.
Definition stage4 D := above (stage3 D) (strlit "attempt_l3").
Theorem rule4 D b : cost D (routine guestFn_run_attempt) b ->
 cost (stage4 D) (routine guestFn_attempt_l4) (4+b).
Proof.
 intros A. cbn [routine guestFn_attempt_l4 body].
 replace (4+b) with (1+(3+b)+0+0) by lia.
 apply Meter.dec. apply Meter.seq;[|apply promote,leaf;exact I].
 apply MeterCall.caught;[exact (propagate (stage3 D) _ none _ _ code_attempt_l3 (rule3 D b A))|].
 apply (Mapped.chain _ _ 0 0);apply leaf;exact I.
Qed.
Definition stage5 D := above (stage4 D) (strlit "attempt_l4").
Theorem rule5 D b : cost D (routine guestFn_run_attempt) b ->
 cost (stage5 D) (routine guestFn_attempt_l5) (5+b).
Proof.
 intros A. cbn [routine guestFn_attempt_l5 body].
 replace (5+b) with (1+(4+b)+0+0) by lia.
 apply Meter.dec. apply Meter.seq;[|apply promote,leaf;exact I].
 apply MeterCall.caught;[exact (propagate (stage4 D) _ none _ _ code_attempt_l4 (rule4 D b A))|].
 apply (Mapped.chain _ _ 0 0);apply leaf;exact I.
Qed.
Definition stage6 D := above (stage5 D) (strlit "attempt_l5").
Theorem rule6 D b : cost D (routine guestFn_run_attempt) b ->
 cost (stage6 D) (routine guestFn_attempt_l6) (6+b).
Proof.
 intros A. cbn [routine guestFn_attempt_l6 body].
 replace (6+b) with (1+(5+b)+0+0) by lia.
 apply Meter.dec. apply Meter.seq;[|apply promote,leaf;exact I].
 apply MeterCall.caught;[exact (propagate (stage5 D) _ none _ _ code_attempt_l5 (rule5 D b A))|].
 apply (Mapped.chain _ _ 0 0);apply leaf;exact I.
Qed.
Definition stage7 D := above (stage6 D) (strlit "attempt_l6").
Theorem rule7 D b : cost D (routine guestFn_run_attempt) b ->
 cost (stage7 D) (routine guestFn_attempt_l7) (7+b).
Proof.
 intros A. cbn [routine guestFn_attempt_l7 body].
 replace (7+b) with (1+(6+b)+0+0) by lia.
 apply Meter.dec. apply Meter.seq;[|apply promote,leaf;exact I].
 apply MeterCall.caught;[exact (propagate (stage6 D) _ none _ _ code_attempt_l6 (rule6 D b A))|].
 apply (Mapped.chain _ _ 0 0);apply leaf;exact I.
Qed.
Definition stage8 D := above (stage7 D) (strlit "attempt_l7").
Theorem rule8 D b : cost D (routine guestFn_run_attempt) b ->
 cost (stage8 D) (routine guestFn_verify_stateless_new_payload) (8+b).
Proof.
 intros A. cbn [routine guestFn_verify_stateless_new_payload body].
 replace (8+b) with (1+(7+b)+0+0) by lia.
 do 2 apply Meter.dec. apply Meter.seq;[|apply promote,leaf;exact I].
 apply MeterCall.caught;[exact (propagate (stage7 D) _ none _ _ code_attempt_l7 (rule7 D b A))|].
 apply (Mapped.chain _ _ 0 0);apply leaf;exact I.
Qed.
Definition schedule D := above (stage8 D) (strlit "verify_stateless_new_payload").
Theorem entry_cost D b : cost D (routine guestFn_run_attempt) b ->
 valid (schedule D) (only (strlit "verify_stateless_new_payload") (8+b)).
Proof. intros H. exact (one _ _ _ _ code_verify_stateless_new_payload (rule8 _ _ H)). Qed.
