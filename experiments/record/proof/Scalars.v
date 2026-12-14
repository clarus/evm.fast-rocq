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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration Guards Affine Access Buffers PairInput BlockRead Requirement Payload DeferredRead Static SliceScan FixedBytes CheckCode MoreCode Subfields GoodSteps.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma read x e y : needs e y -> touch (Assign Local x e) y.
Proof.
 intros A s C r t E R.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|] eqn:G;[exact (A _ C _ G)|injection E as U V;subst;contradiction].
Qed.
Definition beCost := 4+slots 1.
Theorem from_be : callee (strlit "u256_from_be") beCost.
Proof.
 eapply as_callee;[exact code_u256_from_be|]. cbn [routine guestFn_u256_from_be body].
 eapply relax. eapply Mapped.chain;[Static.derive sliced_ok|].
 do 5 apply Mapped.bind. eapply Mapped.chain;[|apply leaf;exact I].
 eapply (Buffers.run _ _ (strlit "p") 1).
 - unfold hi;lia.
 - eapply past_dec;[apply DeferredRead.sum;apply variable;discriminate|].
   apply declare_read,shift_head,byte_read.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
Qed.
Definition wordCost := 1+4292484194155+slots 1.
Theorem scalar : callee (strlit "tx_scalar_word") wordCost.
Proof.
 eapply as_callee;[exact code_tx_scalar_word|]. cbn [routine guestFn_tx_scalar_word body].
 eapply relax. eapply Charge.after with (b:=4292484194155);[apply sliced_ok;vm_compute;reflexivity|].
 eapply Mapped.chain;[Static.derive sliced_ok|]. do 2 apply Mapped.bind.
 eapply Mapped.chain;[|apply leaf;exact I].
 eapply (affine _ _ (Op Add [Subfields.base (strlit "f");ref (strlit "j")]) 1).
 - unfold hi;lia.
 - apply Access.prefix,read,BlockRead.op_second,byte_read.
 - apply (Subfields.advance _ (strlit "j"));[Subfields.keep|reflexivity|intros s w H;exists w;exact H|apply shift_var;reflexivity].
 - Static.derive sliced_ok.
 - reflexivity.
Qed.
Definition scalarCosts :=
 freshPrice (freshPrice (freshPrice (sliced) (strlit "u256_from_be") beCost) (strlit "tx_scalar_word") wordCost) (strlit "decode_blob_hashes") (1+GoodSteps.slices+(1+2+(GoodSteps.keys+0))).
Lemma scalarCosts_ok : menu scalarCosts.
Proof. unfold scalarCosts.
 apply insert;[|exact GoodSteps.hashes].
 apply insert;[|exact scalar].
 apply insert;[|exact from_be].
 exact sliced_ok.
Qed.
