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
From Candidate.Round Require Import Mapped Charge Progress WordData Contract Invoke Carried AtZero JumpStep MergeMove Meter Scoped Walks HeaderRange MergeInner MergeClip MergePath EmptyMerge MergeZero MergeWidth Quiet Rate MoreCode EncodeScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma one_pass p q r f b c :
 scoped window (While inside (merge (core p q r))) b ->
 Meter.finite f c ->
 scoped MergeWidth.active (merge_pass p q r f) (b+c).
Proof.
 intros A B. unfold merge_pass. apply (Scoped.dec _ window).
 - intros s v (w&U&L) E. injection E as E;subst v. split.
   + exists 0;split;[apply WordData.local|lia].
   + exists w;split;[apply fresh_scope;[discriminate|assumption]|exact L].
 - eapply (Scoped.seq _ (fun _=>True));[exact A|intros;exact I|apply weaken;assumption].
Qed.
Definition begin p q r f z := Dec width One (lit 1) (Seq (While outside (merge_pass p q r f)) z).
Lemma many p q r f z b c :
 motion unitUp width (merge (core p q r))=Some false ->
 motion unitUp lim (merge (core p q r))=Some false ->
 next (merge_pass p q r f) -> scoped MergeWidth.active (merge_pass p q r f) b ->
 Meter.finite z c -> Meter.finite (begin p q r f z) (64*(1+b)+c).
Proof.
 intros M A D B C. apply (Scoped.no_test (fun _=>True));[auto|].
 unfold begin. apply (Scoped.dec _ (has width (W (2^0)))).
 - intros s v _ E;injection E as E;subst v. apply WordData.local.
 - eapply (Scoped.seq _ (fun _=>True));[|intros;exact I|apply weaken;exact C].
   exact (passes _ _ D (no_pass p q r f M A) B 64 0 eq_refl).
Qed.
Definition proof : {b:N | Meter.finite (routine guestFn_sort_elems) b}.
Proof.
 eexists. cbn [routine guestFn_sort_elems body].
 eapply Quiet.seq;[Rate.derive encoded_ok|].
 do 2 Rate.use_entry encoded_ok. do 2 apply Quiet.dec.
 eapply many;[reflexivity|reflexivity|MergeWidth.derive| |Rate.derive encoded_ok].
 eapply one_pass;[|Rate.derive encoded_ok].
 eapply MergePath.middle;[unfold core;MergeClip.derive|reflexivity|].
 unfold merge,stage,core. Rate.separate encoded_ok.
 eapply MergeInner.priced;[MergeMove.derive|reflexivity|Rate.derive encoded_ok].
Defined.
Definition fee := Eval vm_compute in proj1_sig proof.
Theorem cost : child blank (strlit "sort_elems") fee.
Proof.
 eapply Meter.assign;[exact code_sort_elems|].
 assert (B:proj1_sig proof=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig proof).
Qed.
Eval vm_compute in fee.
