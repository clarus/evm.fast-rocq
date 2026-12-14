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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Iteration Meter Quiet Rate TablesRead QuietRead TableRange TableLoop Scoped Carried LinkWord TableCost Resolve BufferBound AuditCode CheckCode MoreCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition cached :=
 freshPrice (freshPrice (freshPrice (freshPrice (TableCost.lower) (strlit "memeq") BufferBound.price) (strlit "memcpy") BufferBound.price) (strlit "memzero") BufferBound.price) (strlit "_resolve_step") Resolve.fee.
Lemma cached_ok : free cached.
Proof. unfold cached.
 apply Meter.insert;[|exact Resolve.cost].
 apply Meter.insert;[|apply include;exact BufferBound.zero].
 apply Meter.insert;[|apply include;exact BufferBound.copy].
 apply Meter.insert;[|apply include;exact BufferBound.equal].
 exact TableCost.lower_ok.
Qed.
Definition testRun : {b:N | Meter.finite (routine guestFn_htab_has) b}.
Proof.
 eexists. cbn [routine guestFn_htab_has body].
 Rate.derive cached_ok.
Defined.
Definition lookupPrice := Eval vm_compute in proj1_sig testRun.
Theorem lookup : child blank (strlit "htab_has") lookupPrice.
Proof.
 eapply Meter.assign;[exact code_htab_has|].
 assert (B:proj1_sig testRun=lookupPrice) by (vm_cast_no_check (eq_refl lookupPrice)).
 rewrite <- B;exact (proj2_sig testRun).
Qed.
Eval vm_compute in lookupPrice.
Definition newer :=
 freshPrice (cached) (strlit "htab_has") lookupPrice.
Lemma newer_ok : free newer.
Proof. unfold newer.
 apply Meter.insert;[|exact lookup].
 exact cached_ok.
Qed.
Definition run : {b:N | Meter.finite (routine guestFn_validate_block_access_list_gas_limit) b}.
Proof.
 eexists. cbn [routine guestFn_validate_block_access_list_gas_limit body].
 apply Quiet.dec.
 eapply TableLoop.begin;[discriminate|reflexivity|].
 eapply (Scoped.seq _ (fun _=>True));[|auto|apply Scoped.weaken;Rate.derive newer_ok].
 eapply TableLoop.loop;[reflexivity|reflexivity|clean_table|apply TableLoop.global;clean_table|].
 Rate.use_entry newer_ok.
 eapply Quiet.seq;[|Rate.derive newer_ok]. eapply Quiet.branch;[|Rate.derive newer_ok].
 do 3 apply Quiet.dec. eapply Quiet.seq;[Rate.derive newer_ok|].
 eapply TableLoop.begin;[discriminate|apply distinct;discriminate|].
 eapply TableLoop.loop;[reflexivity|reflexivity|clean_table|apply TableLoop.local;TableCost.stable|Rate.derive newer_ok].
Defined.
Definition fee := Eval vm_compute in proj1_sig run.
Theorem cost : child blank (strlit "validate_block_access_list_gas_limit") fee.
Proof.
 eapply Meter.assign;[exact code_validate_block_access_list_gas_limit|].
 assert (B:proj1_sig run=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig run).
Qed.
Eval vm_compute in fee.
Definition setRun : {b:N | Meter.finite (routine guestFn_htab_set) b}.
Proof.
 eexists. cbn [routine guestFn_htab_set body].
 Rate.separate newer_ok. exact (LinkWord.cost true).
Defined.
Definition setPrice := Eval vm_compute in proj1_sig setRun.
Theorem add : child blank (strlit "htab_set") setPrice.
Proof.
 eapply Meter.assign;[exact code_htab_set|].
 assert (B:proj1_sig setRun=setPrice) by (vm_cast_no_check (eq_refl setPrice)).
 rewrite <- B;exact (proj2_sig setRun).
Qed.
Eval vm_compute in setPrice.
