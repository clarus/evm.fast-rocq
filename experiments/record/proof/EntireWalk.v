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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards Affine Access WordData Cyclic Volume WalkCost HeaderReturn RlpHeader ReadFrame ValidateList BlockCode Measured ItemTotal CountWalk Walker.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Lemma position s v a : eval s (ref ptr)=Some v ->
 eval (set_var pos v s) (Op Add [ref ptr;ref len])=Some a ->
 exists base (z:word 64),v=V base /\ a=V (plus base (w2n z)).
Proof.
 intros P A. destruct (operator _ _ _ _ A) as (w&->).
 apply sum_eval in A as (x&y&X&Y&->).
 cbn [eval ref set_var locals set_locals] in X;rewrite FLOOKUP_UPDATE in X.
 destruct (decide _) in X;[discriminate|].
 cbn [eval ref] in P. rewrite P in X. injection X as J;subst;exists x,y.
 unfold plus;rewrite id_n;auto.
Qed.
Theorem full_body s : proper s ->
 cert s (routine guestFn__rlp_validate_items_body) WalkCost.ceiling (fun _=>True) any.
Proof.
 intros C. cbn [routine guestFn__rlp_validate_items_body body].
 eapply (let_in _ _ _ _ (V (W 0)));[reflexivity|]. apply Contract.dec;intros v P.
 apply Contract.dec;intros a A. destruct (position _ _ _ P A) as (base&z&->&->).
 eapply (let_in _ _ _ _ (V (W 1)));[reflexivity|].
 rewrite <- (N.add_0_r WalkCost.ceiling).
 eapply (Contract.seq _ _ _ _ _ (fun _=>True)).
 - eapply widen;[|exact (capped base (w2n z))]. apply loop_price;[apply word_span|].
   unfold frame;rewrite zero. split;[exact C|]. split;[lia|]. split;[constructor;lia|].
   repeat split;repeat first [apply local|apply fresh_scope;[discriminate|]].
 - intros; eapply Contract.done;[reflexivity|exact I].
Qed.
Theorem priced : callee WalkCost.name WalkCost.ceiling.
Proof.
 eapply as_callee;[exact code__rlp_validate_items_body|]. intros s C. exact (pay _ _ _ _ _ (full_body _ C)).
Qed.
