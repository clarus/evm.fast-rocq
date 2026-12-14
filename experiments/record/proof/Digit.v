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
From Candidate.Round Require Import Mapped WordData Under HeaderRange Contract Invoke Iteration.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition max32 : N := 4294967295.
Lemma merge (a b:word 64) : w2n a <= max32 -> w2n b<=max32 -> w2n (word_or a b)<=max32.
Proof.
 intros A B. unfold word_or. rewrite w2n_n2w.
 assert (M: forall n,n<=max32 -> N.log2 n < 32).
 { intros n H. destruct (N.eq_dec n 0) as [->|P];[reflexivity|].
   apply N.log2_lt_pow2;unfold max32 in *;lia. }
 assert (K:N.lor (w2n a) (w2n b)<2^32).
 { destruct (N.eq_dec (N.lor (w2n a) (w2n b)) 0) as [->|P];[reflexivity|].
   apply N.log2_lt_pow2;[lia|]. rewrite N.log2_lor. specialize (M _ A) as U. specialize (M _ B);lia. }
 change (dimword 64) with (2^64). unfold max32;rewrite N.mod_small by lia;lia.
Qed.
Lemma raised i : i<32 -> w2n (word_lsl (W 1) i)<=max32.
Proof.
 intros P. unfold W. rewrite word_lsl_n2w. change (dimindex 64 - 1) with 63.
 rewrite (proj2 (N.ltb_ge _ _)) by lia.
 assert (L:2^i<2^32) by (apply N.pow_lt_mono_r;lia).
 rewrite w2n_n2w. change (dimword 64) with (2^64). unfold max32;rewrite N.mod_small by lia;lia.
Qed.
Lemma digit s i : i<32 -> has di (W i) s -> small dq max32 s ->
 exists w, gives s quotExp w /\ w2n w<=max32.
Proof.
 intros L A [z [B C]]. unfold has in A,B.
 exists (word_or z (word_or (word_lsl (W 1) i) (W 0))). split.
 - unfold gives;cbn [quotExp ref lit eval OPT_MMAP]. rewrite A,B.
   cbn [valN V ValWord wordLang.word_sh].
   rewrite natural by lia. unfold wordLang.word_sh. change (dimindex 64) with 64.
   rewrite (proj2 (N.leb_gt 64 i)) by lia. rewrite !Bool.andb_false_r. reflexivity.
 - apply merge;[exact C|apply merge;[apply raised;exact L|rewrite natural by lia;lia]].
Qed.
Definition run i s := i<=32 /\ has di (W i) s /\ small dq max32 s.
Definition bodyStep x y z := Seq (Assign Local di (Op Sub [ref di;lit 1]))
  (Seq (Assign Local dr x) (If y (Seq (Assign Local dr z) (Assign Local dq quotExp)) Skip)).
Lemma step x y z i s (R:Result) : run i s -> enabled dtest s ->
 0<i /\ cert (dec_clock s) (bodyStep x y z) 0 (Iteration.credit run i) R.
Proof.
 intros (L&A&B) E.
 destruct (ReachGuard.test true _ _ _ E) as [v [w [V [U H]]]].
 injection V as V;subst v. change (has di w s) in U.
 assert (X: w=W i) by (unfold has in A,U;rewrite A in U;injection U as X;auto).
 subst w. rewrite !signed_index in H by (try rewrite natural by lia;try lia;try reflexivity).
 change (0+2^63 < w2n (W i)+2^63) in H. rewrite (natural i) in H by lia.
 assert (P:0<i) by lia. split;[exact P|].
 unfold bodyStep; eapply (write_local _ _ _ (V (W (i-1))));[apply sub_n;[exact A|reflexivity|lia|lia]|].
 apply assign_checked. intros a C. apply split_if.
 - intros. apply assign_checked. intros v' D.
   match goal with |- cert ?t _ _ _ _ =>
    assert (T:has di (W (i-1)) t) by (do 2 (apply fresh_scope;[discriminate|]);apply WordData.local);
    assert (Q:small dq max32 t) by (do 3 (apply fresh;[discriminate|]);exact B) end.
   destruct (digit _ (i-1) ltac:(lia) T Q) as [u [J K]].
   eapply Invoke.assign;[exact J|]. exists (i-1);split;[lia|].
   split;[lia|]. split;[apply fresh_scope;[discriminate|exact T]|].
   exists u;split;[apply WordData.local|assumption].
 - intros. apply Contract.skip. exists (i-1);split;[lia|].
   split;[lia|]. split;[apply fresh_scope;[discriminate|apply WordData.local]|].
   do 2 (apply fresh;[discriminate|]);exact B.
Qed.
