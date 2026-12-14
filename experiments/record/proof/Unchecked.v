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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards Affine Access WordData Cyclic Volume WalkCost RlpRead HeaderReturn RlpHeader ReadFrame ValidateList BlockCode Measured ItemTotal CountWalk MoreCode Catch.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck ReadLength.
Definition rest := match routine guestFn_rlp_item_total_unchecked with Dec _ _ _ a=>a|_=>Skip end.
Lemma large s x y z (u p:exp 64) b l :
 proper s -> l<=8 -> gives s u (W l) ->
 cert s (Dec x One u (DecCall y One RlpRead.name [z;ref x] (panLang.Return p))) 10 b any.
Proof.
 intros C U L. eapply let_in;[exact L|].
 eapply (Invoke.call _ _ _ 9 0).
 - apply (RlpRead.call_price l);[exact C|exact U|apply var,local].
 - intros;apply arbitrary_ret.
Qed.
Lemma tails s n : proper s -> n<256 -> gives s (ref firstByte) (W n) ->
 cert s rest 10 (fun _=>True) any.
Proof.
 intros C L N. cbn [rest routine guestFn_rlp_item_total_unchecked body].
 eapply (choose_lt _ n);[exact N|lia|lia|intros;apply arbitrary_ret|]. intros B.
 eapply (choose_le _ n);[exact N|lia|lia|intros;apply arbitrary_ret|]. intros D.
 eapply (choose_le _ n);[exact N|lia|lia| |].
 - intros J. eapply (large _ _ _ _ _ _ _ (n-183));[exact C|lia|].
   apply sub_n;[exact N|reflexivity|lia|lia].
 - intros J. eapply (choose_le _ n);[exact N|lia|lia|intros;apply arbitrary_ret|]. intros K.
   eapply (large _ _ _ _ _ _ _ (n-247));[exact C|lia|]. apply sub_n;[exact N|reflexivity|lia|lia].
Qed.
Theorem cost : callee (strlit "rlp_item_total_unchecked") 10.
Proof.
 eapply as_callee;[exact code_rlp_item_total_unchecked|]. intros s C.
 eapply (pay _ _ _ (fun _=>True) any). apply Contract.dec. intros v E.
 destruct (ReadLength.byte_result _ _ _ E) as (w&->&L).
 apply (tails _ (w2n w));[exact C|exact L|rewrite id_n;apply var,local].
Qed.
