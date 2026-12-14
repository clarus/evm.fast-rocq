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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration Guards Affine Access Buffers PairInput BlockRead Requirement Payload DeferredRead Static SliceScan FixedBytes CheckCode MoreCode Subfields GoodSteps Scalars ScalarCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Ltac price_call ok :=
 lazymatch goal with
 | |- bound (DecCall _ _ ?f _ _) _ =>
  let t:=type of ok in lazymatch t with menu ?m =>
  let b:=eval vm_compute in (m f) in
  lazymatch b with Some ?a=>eapply Charge.after;
   [exact (ok f a (eq_refl (Some a) <: m f=Some a))|] end end
 end.
Definition scalarRun : {b:N | callee (strlit "tx_scalar_u256") b}.
Proof.
 eexists. eapply as_callee;[exact code_tx_scalar_u256|]. cbn [routine guestFn_tx_scalar_u256 body].
 Static.derive scalarCosts_ok.
Defined.
Definition wideCost := Eval vm_compute in proj1_sig scalarRun.
Theorem scalar : callee (strlit "tx_scalar_u256") wideCost.
Proof.
 assert (B:proj1_sig scalarRun=wideCost) by (vm_cast_no_check (eq_refl wideCost)).
 rewrite <- B;exact (proj2_sig scalarRun).
Qed.
Eval vm_compute in wideCost.
Definition items :=
 freshPrice (scalarCosts) (strlit "tx_scalar_u256") wideCost.
Lemma items_ok : menu items.
Proof. unfold items.
 apply insert;[|exact scalar].
 exact scalarCosts_ok.
Qed.
Ltac outer :=
 do 2 price_call items_ok.
Ltac start_lists :=
 outer;apply Mapped.bind;eapply Mapped.chain;[|apply leaf;exact I];
 eapply (Subfields.read _ (strlit "lst") ix);[apply dec_call_read,word_read|Subfields.keep|reflexivity|].
Definition authRun : {b:N | callee (strlit "decode_authorizations") b}.
Proof.
 eexists. eapply as_callee;[exact code_decode_authorizations|]. cbn [routine guestFn_decode_authorizations body].
 start_lists. Static.derive items_ok.
Defined.
Definition authFee := Eval vm_compute in proj1_sig authRun.
Theorem auth : callee (strlit "decode_authorizations") authFee.
Proof.
 assert (B:proj1_sig authRun=authFee) by (vm_cast_no_check (eq_refl authFee)).
 rewrite <- B;exact (proj2_sig authRun).
Qed.
Eval vm_compute in authFee.
Definition listRun : {b:N | callee (strlit "decode_access_list") b}.
Proof.
 eexists. eapply as_callee;[exact code_decode_access_list|]. cbn [routine guestFn_decode_access_list body].
 start_lists.
 do 2 (price_call items_ok;eapply Mapped.chain;[Static.derive items_ok|]).
 do 4 price_call items_ok. apply Mapped.bind. eapply Mapped.chain;[|Static.derive items_ok].
 eapply GoodSteps.inner;[discriminate|discriminate|reflexivity|reflexivity|apply leaf;exact I].
Defined.
Definition listFee := Eval vm_compute in proj1_sig listRun.
Theorem access : callee (strlit "decode_access_list") listFee.
Proof.
 assert (B:proj1_sig listRun=listFee) by (vm_cast_no_check (eq_refl listFee)).
 rewrite <- B;exact (proj2_sig listRun).
Qed.
Eval vm_compute in listFee.
Definition sequences :=
 freshPrice (freshPrice (items) (strlit "decode_access_list") listFee) (strlit "decode_authorizations") authFee.
Lemma sequences_ok : menu sequences.
Proof. unfold sequences.
 apply insert;[|exact auth].
 apply insert;[|exact access].
 exact items_ok.
Qed.
