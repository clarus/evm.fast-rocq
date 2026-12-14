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
From Candidate.Round Require Import Mapped Charge Progress WordData Meter MeterCall Quiet Scoped Walks Rate EncodeCode EncodeScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition next x := Assign Local x (Op Add [ref x;lit 1]).
Lemma skip_if e p s r t : evaluate (Seq (If e Break Skip) p,s)=(r,t) -> stays r ->
 evaluate (p,s)=(r,t).
Proof.
 intros E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] in E;try (injection E as U V;subst;contradiction).
 destruct (negb _) in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
 [injection E as U V;subst;contradiction|exact E].
Qed.
Lemma shorten x n e p b : n<2^64 -> motion unitUp x p=Some true ->
 Meter.finite (Seq (If e Break Skip) p) b ->
 Meter.finite (While (Cmp Lower (ref x) (lit n)) (Seq (If e Break Skip) p)) (n*(1+b)).
Proof.
 intros L A. apply (repeated _ _ (fun s=>n-number x s)).
 split;[intros;lia|]. intros s C G.
 destruct (ReachGuard.test false _ _ _ G) as [w [v [H [W U]]]].
 change (Some (V (WordData.W n))=Some (V v)) in W;injection W as W;subst v.
 change (w2n w<w2n (WordData.W n)) in U. rewrite natural in U by assumption.
 change (has x w s) in H. rewrite (numeric _ _ _ H). split;[lia|].
 intros r t E R. pose proof (skip_if _ _ _ _ _ E R) as F.
 pose proof (proj2 (MotionProof.sound _ _ _ _ A _ (dec_clock s) _ _ H F
   ltac:(destruct r as [[]|];try contradiction;exact I))) as P.
 rewrite (numeric _ _ _ P). cbn [change_word unitUp]. rewrite after_add;
 change (w2n (n2w 1:word 64)) with 1;unfold last;lia.
Qed.
Definition proof : {b:N | Meter.finite (routine guestFn_encode_account) b}.
Proof.
 eexists. cbn [routine guestFn_encode_account body].
 Rate.separate encoded_ok. eapply shorten;[lia|reflexivity|Rate.derive encoded_ok].
Defined.
Definition fee := Eval vm_compute in proj1_sig proof.
Theorem cost : child blank (strlit "encode_account") fee.
Proof.
 eapply Meter.assign;[exact code_encode_account|].
 assert (B:proj1_sig proof=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig proof).
Qed.
Eval vm_compute in fee.
