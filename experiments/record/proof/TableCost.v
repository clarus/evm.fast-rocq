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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Iteration Meter Quiet Rate TablesRead QuietRead TableRange TableLoop Scoped Carried LinkWord Unrestricted FastScan AuditCode CheckCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition extended :=
 freshPrice (freshPrice (freshPrice (fast) (strlit "htab_find_leaf") 3888119743) (strlit "divmnu") Unrestricted.fee) (strlit "bn_divmnu") Unrestricted.fee.
Lemma extended_ok : free extended.
Proof. unfold extended.
 apply Meter.insert;[|apply include;exact Unrestricted.wide].
 apply Meter.insert;[|apply include;exact Unrestricted.cost].
 apply Meter.insert;[|exact LinkWord.seek].
 exact fast_ok.
Qed.
Definition testRun : {b:N | Meter.finite (routine guestFn_htab_has) b}.
Proof.
 eexists. cbn [routine guestFn_htab_has body].
 Rate.derive extended_ok.
Defined.
Definition lookupPrice := Eval vm_compute in proj1_sig testRun.
Theorem lookup : child blank (strlit "htab_has") lookupPrice.
Proof.
 eapply Meter.assign;[exact code_htab_has|].
 assert (B:proj1_sig testRun=lookupPrice) by (vm_cast_no_check (eq_refl lookupPrice)).
 rewrite <- B;exact (proj2_sig testRun).
Qed.
Eval vm_compute in lookupPrice.
Definition lower :=
 freshPrice (extended) (strlit "htab_has") lookupPrice.
Lemma lower_ok : free lower.
Proof. unfold lower.
 apply Meter.insert;[|exact lookup].
 exact extended_ok.
Qed.
Lemma if_keep x e p q : Carried.keeps x p -> Carried.keeps x q ->
 Carried.keeps x (If e p q).
Proof.
 intros A B s t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try discriminate E.
 destruct (negb _);[exact (A _ _ E)|exact (B _ _ E)].
Qed.
Ltac stable := first [conserve |apply Carried.called;[discriminate|stable]|
 apply Carried.seq;stable|apply if_keep;stable].
Definition run : {b:N | Meter.finite (routine guestFn_validate_block_access_list_gas_limit) b}.
Proof.
 eexists. cbn [routine guestFn_validate_block_access_list_gas_limit body].
 apply Quiet.dec.
 eapply TableLoop.begin;[discriminate|reflexivity|].
 eapply (Scoped.seq _ (fun _=>True));[|auto|apply Scoped.weaken;Rate.derive lower_ok].
 eapply TableLoop.loop;[reflexivity|reflexivity|clean_table|apply TableLoop.global;clean_table|].
 Rate.use_entry lower_ok.
 eapply Quiet.seq;[|Rate.derive lower_ok]. eapply Quiet.branch;[|Rate.derive lower_ok].
 do 3 apply Quiet.dec. eapply Quiet.seq;[Rate.derive lower_ok|].
 eapply TableLoop.begin;[discriminate|apply distinct;discriminate|].
 eapply TableLoop.loop;[reflexivity|reflexivity|clean_table|apply TableLoop.local;stable|Rate.derive lower_ok].
Defined.
Definition fee := Eval vm_compute in proj1_sig run.
Theorem cost : child blank (strlit "validate_block_access_list_gas_limit") fee.
Proof.
 eapply Meter.assign;[exact code_validate_block_access_list_gas_limit|].
 assert (B:proj1_sig run=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig run).
Qed.
Eval vm_compute in fee.
