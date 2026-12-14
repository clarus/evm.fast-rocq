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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
From Galette.HOL.src.n_bit Require Import byte.
Import WordData.
Definition octet m (big:bool) a : word 64 :=
 w2w (get_byte a (theWord (m (byte_align a))) big).
Definition clear m big a len :=
 forall i,i<len->octet m big (plus a i)=W 0.
Lemma clear_empty m big a : clear m big a 0.
Proof. intros i H;lia. Qed.
Lemma extend m big a i : clear m big a i->octet m big (plus a i)=W 0->
 clear m big a (i+1).
Proof.
 intros C E j J;destruct (N.eq_dec i j) as [->|];[exact E|apply C;lia].
Qed.
Lemma fail m big a i len : i<len->octet m big (plus a i)<>W 0->~clear m big a len.
Proof. intros A B C;exact (B (C i A)). Qed.
Lemma loaded s e a v : WordData.gives s e a->eval s (LoadByte e)=Some v->
 v=V (octet (memory s) (be s) a).
Proof.
 intros A B. unfold WordData.gives in A. cbn [eval] in B;rewrite A in B.
 cbn [V ValWord mem_load_byte] in B. unfold mem_load_byte in B. unfold octet.
 destruct (memory s (byte_align a)). destruct (classical_dec _);[injection B as <-;reflexivity|discriminate B].
Qed.
Lemma align_at a i : area a 32 -> i<32 ->
 byte_align (plus a i)=plus a (i/8*8).
Proof.
 intros A H. apply word_eq_w2n. unfold byte_align;rewrite w2n_align.
 change (w2n (plus a i)/8*8=w2n (plus a (i/8*8))).
 rewrite (offset _ _ i A ltac:(lia)),(offset _ _ (i/8*8) A ltac:(lia)).
 unfold area in A;lia.
Qed.
Lemma view m n a i big : area a 32->i<32->read m a=read n a->
 octet m big (plus a i)=octet n big (plus a i).
Proof.
 intros A I R. unfold read,assemble,V,ValWord in R.
 injection R as B C D E. unfold octet;rewrite (align_at _ _ A I).
 assert (K:i/8*8=0 \/ i/8*8=8 \/ i/8*8=16 \/ i/8*8=24) by lia.
 destruct K as [-> | [-> | [-> | ->]]];try rewrite zero;congruence.
Qed.
Lemma clear_eq m n a big : area a 32->read m a=read n a->
 (clear m big a 32<->clear n big a 32).
Proof.
 intros A R;split;intros C i I;[rewrite <- (view m n a i big A I R)|rewrite (view m n a i big A I R)];apply C,I.
Qed.
Lemma hash_eq m n a : read m a=read n a->code4 m a=code4 n a.
Proof.
 unfold read,assemble,V,ValWord,code4;intros H;injection H as A B C D.
 rewrite A,B,C,D;reflexivity.
Qed.
Lemma order p s r t : run p s r t->be t=be s.
Proof. intros [E H];exact (proj1 (proj2 (proj2 (evaluate_invariants _ _ _ _ E)))). Qed.
