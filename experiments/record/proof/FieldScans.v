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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Meter MeterCall Quiet Scoped Walks Rate Knowledge MoreCode EncodeScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma quad x : needs (panLang.Load (Comb [One;One;One;One]) x) x.
Proof.
 intros s C v H. cbn [eval] in H. destruct (eval s x) as [[[w]| | ]|] eqn:A;try discriminate H.
 cbn [mem_load mem_load_f] in H. destruct (classical_dec _) as [X|X] in H;[|discriminate H].
 exists w;split;[exact A|exact (word_mapped _ _ C X)].
Qed.
Lemma known e p c b : plan e p=Some c -> Meter.finite p b ->
 Meter.finite (While e p) (reserve Knowledge.blank c p*(1+b)).
Proof.
 intros A B. eapply no_test;[intros;apply blank_ok|exact (Rate.counted Knowledge.blank _ _ _ _ A B)].
Qed.
Ltac stride x := eapply (Walks.array _ _ (strlit x) ix 32);
 [unfold hi;lia|apply declare_read,quad|reflexivity|reflexivity|Rate.derive encoded_ok].
Definition poly : {b:N | Meter.finite (routine guestFn_fq_poly_submul) b}.
Proof.
 eexists. cbn [routine guestFn_fq_poly_submul body].
 Rate.separate encoded_ok. stride "b".
Defined.
Definition polyPrice := Eval vm_compute in proj1_sig poly.
Theorem sub : child Meter.blank (strlit "fq_poly_submul") polyPrice.
Proof.
 eapply Meter.assign;[exact code_fq_poly_submul|].
 assert (B:proj1_sig poly=polyPrice) by (vm_cast_no_check (eq_refl polyPrice)).
 rewrite <- B;exact (proj2_sig poly).
Qed.
Eval vm_compute in polyPrice.
Definition multiply : {b:N | Meter.finite (routine guestFn_fq12_mul) b}.
Proof.
 eexists. cbn [routine guestFn_fq12_mul body].
 Rate.separate encoded_ok. eapply known;[reflexivity|]. Rate.separate encoded_ok. stride "a".
Defined.
Definition mulPrice := Eval vm_compute in proj1_sig multiply.
Theorem mul : child Meter.blank (strlit "fq12_mul") mulPrice.
Proof.
 eapply Meter.assign;[exact code_fq12_mul|].
 assert (B:proj1_sig multiply=mulPrice) by (vm_cast_no_check (eq_refl mulPrice)).
 rewrite <- B;exact (proj2_sig multiply).
Qed.
Eval vm_compute in mulPrice.
