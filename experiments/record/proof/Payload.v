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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Halve Estimate Sweep RecordWrites Bindings.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Definition pointer x i stride := Op Add [ref x;Panop Mul [ref i;lit stride]].
Definition roots := strlit "roots".
Definition txs := strlit "txs".
Lemma point_step p x i k : motion unitUp x p=Some false -> motion unitUp i p=Some true ->
 shifts p (pointer x i k) k.
Proof.
 intros X I. replace k with (1*k) at 2 by lia.
 exact (sum_shifts _ _ _ _ _ (fixed_var _ _ X) (mul_shifts _ _ 1 k (shift_var _ _ 1 I))).
Qed.
Lemma priced_point e p x i k b : 0<k<=hi -> touch p (pointer x i k) ->
 motion unitUp x p=Some false -> motion unitUp i p=Some true ->
 estimate leaves p=Some b -> bound (While e p) (slots k*(1+b)).
Proof.
 intros L A X I E. apply (affine _ _ _ _ _ L A (point_step _ _ _ _ X I)).
 exact (estimate_sound _ leaves_ok _ _ E).
Qed.
Ltac payload_price :=
 lazymatch goal with
 | |- bound (Dec _ _ _ _) _ => apply Mapped.bind;payload_price
 | |- bound (Seq _ _) _ => eapply Mapped.chain;[payload_price|payload_price]
 | |- bound (DecCall _ _ ?f _ _) _ =>
    let est := eval vm_compute in (leaves f) in
    lazymatch est with Some ?b =>
      eapply Charge.after;[exact (leaves_ok f b eq_refl)|payload_price] end
 | |- bound (While (Cmp Less _ (Var Local (strlit "ntx"))) _) _ =>
    eapply (priced_point _ _ txs ix 16);
     [unfold hi;lia|apply Access.prefix,call_read,word_read|reflexivity|reflexivity|reflexivity]
 | |- bound (While _ _) _ =>
    eapply (priced_point _ _ roots ix 32);
     [unfold hi;lia|apply Access.prefix,writes_htr_withdrawal|reflexivity|reflexivity|reflexivity]
 | |- bound ?p _ =>
    let est := eval vm_compute in (estimate leaves p) in
    lazymatch est with Some ?b => exact (estimate_sound _ leaves_ok p b eq_refl) end
 end.
Definition measure : {b:N | bound (routine guestFn_htr_payload) b}.
Proof. eexists. cbn [routine guestFn_htr_payload body]. payload_price. Defined.
Definition payloadPrice := Eval vm_compute in proj1_sig measure.
Theorem cost : callee (strlit "htr_payload") payloadPrice.
Proof.
 apply (as_callee _ _ _ code_htr_payload).
 assert (B:proj1_sig measure=payloadPrice) by (vm_cast_no_check (eq_refl payloadPrice)).
 rewrite <- B. exact (proj2_sig measure).
Qed.
Eval vm_compute in payloadPrice.
