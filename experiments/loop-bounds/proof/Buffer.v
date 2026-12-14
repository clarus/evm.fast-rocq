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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet.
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
Definition area a len := w2n a+len<2^64 /\ w2n a mod 8=0.
Definition full a := area a 416.
Definition separate a b := w2n a+416<=w2n b \/ w2n b+416<=w2n a.
Definition within a len w := w2n a<=w2n w<w2n a+len.
Definition limited a len m n :=
 forall w, ~within a len w -> n w=m w.
Definition preserve a len m n :=
 forall w,within a len w->n w=m w.
Lemma linked a b : separate a b->separate b a.
Proof. unfold separate;tauto. Qed.
Lemma same a len m : limited a len m m.
Proof. intros w H;reflexivity. Qed.
Lemma join a len m n o : limited a len m n -> limited a len n o ->limited a len m o.
Proof. intros A B w H;rewrite (B _ H);apply A,H. Qed.
Lemma enlarge a len b cap m n : w2n b<=w2n a->w2n a+len<=w2n b+cap->
 limited a len m n ->limited b cap m n.
Proof. intros A B C w H;apply C;unfold within in *;lia. Qed.
Lemma away a len b cap m n : (w2n a+len<=w2n b \/ w2n b+cap<=w2n a) ->
 limited a len m n -> preserve b cap m n.
Proof. intros A B w H;apply B;unfold within in *;lia. Qed.
Lemma apart a b m n : separate a b ->limited a 416 m n->preserve b 416 m n.
Proof. exact (away a 416 b 416 m n). Qed.
Lemma included a len b cap m n : w2n b<=w2n a->w2n a+len<=w2n b+cap->
 preserve b cap m n -> preserve a len m n.
Proof. intros A B C w H;apply C;unfold within in *;lia. Qed.
Lemma offset a len i : area a len -> i<=len -> w2n (plus a i)=w2n a+i.
Proof. intros [H _] G;apply small_add;lia. Qed.
Lemma inside a len i : area a len -> i<len -> within a len (plus a i).
Proof. intros A B;unfold within;rewrite (offset _ _ i A ltac:(lia));lia. Qed.
Lemma pos a i : full a -> i<13 -> w2n (loc a i)=w2n a+i*32.
Proof. intros A B;exact (offset _ _ (i*32) A ltac:(lia)). Qed.
Lemma aligned a i : full a -> i<13 -> area (loc a i) 32.
Proof. intros A B. unfold area;rewrite (pos _ _ A B);unfold full,area in A;lia. Qed.
Lemma slot a i m n : full a->i<13->preserve a 416 m n->preserve (loc a i) 32 m n.
Proof.
 intros A B C. eapply included;[| |exact C];rewrite (pos _ _ A B);lia.
Qed.
Lemma store a i m n : full a->i<13->limited (loc a i) 32 m n->limited a 416 m n.
Proof. intros A B C. eapply enlarge;[| |exact C];rewrite (pos _ _ A B);lia. Qed.
Lemma cell a m n : area a 32->preserve a 32 m n->read n a=read m a.
Proof.
 intros A P. unfold read.
 rewrite (P a ltac:(unfold within;lia)), (P _ (inside _ _ 8 A ltac:(lia))),
 (P _ (inside _ _ 16 A ltac:(lia))), (P _ (inside _ _ 24 A ltac:(lia)));reflexivity.
Qed.
Lemma at_slot a i m n : full a->i<13->preserve a 416 m n->read n (loc a i)=read m (loc a i).
Proof. intros A B C;exact (cell _ _ _ (aligned _ _ A B) (slot a i _ _ A B C)). Qed.
