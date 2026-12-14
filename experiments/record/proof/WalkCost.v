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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards Affine Access WordData ScratchArena Cyclic Volume SavedLists RecordIO HeaderReturn Walker Descend ReadFrame BlockCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Implicit Types (base adr:word 64).
Definition remaining base n m := m - 2*potential base n.
Definition useful base n m s := exists k,Walker.valid base n k s /\ m=remaining base n k.
Lemma positive base n k s : Walker.valid base n k s -> enabled cond s ->
 2*potential base n < k.
Proof.
 intros A B. destruct (active _ _ _ _ A B) as (i&e&adr&d&(_&H&K&_)&->).
 pose proof (valid_end _ _ _ _ _ _ K). pose proof (mono base i n ltac:(lia)). unfold watch;lia.
Qed.
Lemma shorten base n m s (R:Result) : n<2^64 -> useful base n m s -> enabled cond s ->
 0<m /\ cert (dec_clock s) step 15 (Iteration.credit (useful base n) m) R.
Proof.
 intros N (k&A&->) B. pose proof (positive _ _ _ _ A B) as H.
 destruct (price_step _ _ _ _ R N A B) as [_ K].
 split;[unfold remaining;lia|]. eapply refine_result;[exact K| |auto].
 intros t (j&L&J). exists (remaining base n j). split;[unfold remaining;lia|].
 exists j;auto.
Qed.
Definition ticks base n := (1+2*volume base n)*(1+15).
Definition ceiling := (1+2*width)*(1+15).
Lemma capped base n : ticks base n<=ceiling.
Proof. unfold ticks,ceiling;pose proof (Volume.limit base n);lia. Qed.
Lemma loop_price base n s (R:Result) : n<2^64 -> frame base n 0 n (W 0) 0 s ->
 cert s (While cond step) (ticks base n) (fun _=>True) R.
Proof.
 intros N H. eapply (iterations (useful base n));[intros;exact I|intros;eapply shorten;eassumption|].
 exists (watch base 0 0). split.
 - right;exists 0,n,(W 0),0;auto.
 - unfold remaining,watch,volume. pose proof (mono base 0 n ltac:(lia));lia.
Qed.
Theorem body_price base n s : proper s -> n<2^64 ->
 has ptr base s -> has len (W n) s ->
 cert s (routine guestFn__rlp_validate_items_body) (ticks base n) (fun _=>True) any.
Proof.
 intros C U P L.
 cbn [routine guestFn__rlp_validate_items_body body].
 eapply (let_in _ _ _ _ (V (W 0)));[reflexivity|].
 eapply (let_in _ _ _ _ (V base));[apply fresh_scope;[discriminate|exact P]|].
 eapply (let_in _ _ _ _ (V (plus base n))).
 - apply WordData.add;apply var;do 2 (apply fresh_scope;[discriminate|]);assumption.
 - eapply (let_in _ _ _ _ (V (W 1)));[reflexivity|].
   rewrite <- (N.add_0_r (ticks base n)).
   eapply (Contract.seq _ _ _ _ _ (fun _=>True)).
   + apply loop_price;[exact U|]. unfold frame;rewrite zero.
     split;[exact C|]. split;[lia|]. split;[constructor;lia|].
     repeat split;repeat first [apply local|apply fresh_scope;[discriminate|]].
   + intros; eapply Contract.done;[reflexivity|exact I].
Qed.
Definition name := strlit "_rlp_validate_items_body".
Lemma target_price base n s x y :
 proper s -> n<2^64 -> gives s x base -> gives s y (W n) ->
 target s name [x;y] (ticks base n) any.
Proof.
 intros C U X Y. apply target_ok;[exact C|]. intros args p loc ret A L.
 cbn [OPT_MMAP] in A. unfold gives in X,Y. rewrite X,Y in A;injection A as J;subst args.
 unfold lookup_code,name in L. rewrite code__rlp_validate_items_body in L.
 change (binding guestFn__rlp_validate_items_body) with
  (Some ([(ptr,One);(len,One)],(routine guestFn__rlp_validate_items_body,One))) in L.
 cbn beta iota in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q G K;subst. apply body_price;[exact C|exact U|reflexivity|reflexivity].
Qed.
Example decimal : ceiling=995358653712.
Proof. reflexivity. Qed.
