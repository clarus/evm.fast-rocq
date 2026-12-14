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
From Candidate.Round Require Import Mapped WordData.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition mask k := N.shiftl (N.ones k) (32-k).
Lemma masked k n : k<=32 -> 0<n<2^32 ->
 (N.land n (mask k)=?0)=(n<?2^(32-k)).
Proof.
 intros K [L U].
 pose proof (proj1 (N.log2_lt_pow2 _ _ L) U) as B.
 destruct (n<?2^(32-k)) eqn:T.
 - apply N.ltb_lt in T. apply N.log2_lt_pow2 in T;[|assumption].
   apply N.eqb_eq,N.bits_inj;intro i. rewrite N.bits_0,N.land_spec.
   destruct (N.lt_ge_cases (N.log2 n) i) as [A|A].
   + rewrite N.bits_above_log2 by assumption;reflexivity.
   + unfold mask;rewrite N.shiftl_spec_low by lia;apply Bool.andb_false_r.
 - apply N.ltb_ge in T. apply N.eqb_neq.
   assert (J:32-k<=N.log2 n) by (apply N.log2_le_pow2;lia).
   intros E. apply (f_equal (fun v=>N.testbit v (N.log2 n))) in E.
   cbn beta in E;rewrite N.bits_0,N.land_spec,N.bit_log2 in E by lia.
   unfold mask in E;rewrite N.shiftl_spec_high,N.ones_spec_low in E by lia;discriminate E.
Qed.
Lemma mask_bound k : k<=32 -> mask k<2^32.
Proof.
 intros K. unfold mask. rewrite N.shiftl_mul_pow2,N.ones_equiv.
 assert (H:2^k*2^(32-k)=2^32) by (rewrite <- N.pow_add_r;f_equal;lia).
 pose proof (N.pow_nonzero 2 (32-k) ltac:(discriminate)). nia.
Qed.
Lemma and_bound n m : n<2^64 -> N.land n m<2^64.
Proof.
 intro A. destruct (N.eq_dec n 0) as [->|H];[reflexivity|].
 destruct (N.eq_dec (N.land n m) 0) as [->|J];[reflexivity|].
 apply N.log2_lt_pow2;[lia|]. pose proof (N.log2_land n m).
 apply N.log2_lt_pow2 in A;lia.
Qed.
Lemma and_number (w v:word 64) : w2n (word_and w v)=N.land (w2n w) (w2n v).
Proof.
 unfold word_and;rewrite w2n_n2w,N.mod_small;[reflexivity|apply and_bound,word_span].
Qed.
Definition cut (w:word 64) := word_and w (W 4294967295).
Lemma split (w:word 64) : w2n (cut w)=w2n w mod 2^32.
Proof.
 unfold cut;rewrite and_number,natural by lia. change 4294967295 with (N.ones 32). apply N.land_ones.
Qed.
Lemma combine (w v:word 64) : 2^31<=w2n w<2^32 ->
 2^31<=w2n (cut (word_or w v))<2^32.
Proof.
 intros H. rewrite split;split;[|apply N.mod_lt;lia].
 assert (T:N.log2 (w2n w)=31).
 { assert (L:31<=N.log2 (w2n w)) by (apply N.log2_le_pow2;lia).
   assert (U:N.log2 (w2n w)<32) by (apply N.log2_lt_pow2;lia). lia. }
 assert (P:N.testbit (w2n (word_or w v) mod 2^32) 31=true).
 { rewrite N.mod_pow2_bits_low by lia.
   unfold word_or;rewrite w2n_n2w. change (dimword 64) with (2^64).
   rewrite N.mod_pow2_bits_low by lia. rewrite N.lor_spec,<- T,N.bit_log2 by lia;reflexivity. }
 destruct (N.lt_ge_cases (w2n (word_or w v) mod 2^32) (2^31)) as [B|B];[|assumption].
 destruct (N.eq_dec (w2n (word_or w v) mod 2^32) 0) as [Z|Z];[rewrite Z in P;discriminate P|].
 apply N.log2_lt_pow2 in B;[|lia]. rewrite N.bits_above_log2 in P by lia. discriminate P.
Qed.
