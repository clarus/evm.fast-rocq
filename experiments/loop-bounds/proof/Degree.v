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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
Import FrameFields Quartet Buffer ByteView WordData.
Implicit Types (i j k len high level low count:N) (big:bool).

(** A nonnegative length encodes signed degree plus one. Length zero is
    the all-zero case and is represented in guest code by the word -1. *)
Definition raw level := word_sub (W level) (W 1).
Definition empty m big a i := clear m big (loc a i) 32.
Definition above m big a len level := forall i,level<=i<len->empty m big a i.
Definition degree m big a len level :=
 level<=len /\ above m big a len level /\ (level<>0->~empty m big a (level-1)).
Definition deg m big a := degree m big a 13.
Lemma previous i : 0<i->i<=13->raw i=W (i-1).
Proof. intros A B;unfold raw;apply minus_n;lia. Qed.
Lemma zero i : raw 0<>W i \/ i>=13.
Proof.
 destruct (N.lt_ge_cases i 13) as [A|A];[left|right;lia].
 intro E. apply (f_equal w2n) in E. rewrite (natural i) in E by lia.
 change (18446744073709551615=i) in E;lia.
Qed.
Lemma choose m big a len : exists level,degree m big a len level.
Proof.
 induction len as [|len IH] using N.peano_ind.
 - exists 0;unfold degree,above;split;[lia|split;[intros i H;lia|congruence]].
 - destruct (classical_dec (empty m big a len)) as [Z|Z].
   + destruct IH as (level&A&B&C). exists level;split;[lia|split;[|assumption]].
     intros i H. destruct (N.eq_dec i len);[subst;exact Z|apply B;lia].
   + exists (N.succ len);split;[lia|split;[intros i H;lia|intros _]].
     rewrite N.sub_1_r,N.pred_succ;exact Z.
Qed.
Lemma upper m big a len level high : degree m big a len level->above m big a len high->
 level<=high.
Proof.
 intros [L [_ P]] B. destruct (N.le_gt_cases level high);[assumption|].
 exfalso;apply (P ltac:(lia)),B;lia.
Qed.
Lemma unique m big a len high low :
 degree m big a len high->degree m big a len low->high=low.
Proof. intros H L;apply N.le_antisymm;[exact (upper _ _ _ _ _ _ H (proj1 (proj2 L)))|exact (upper _ _ _ _ _ _ L (proj1 (proj2 H)))]. Qed.
Lemma same m n big a i : full a ->i<13->read m (loc a i)=read n (loc a i)->
 (empty m big a i <-> empty n big a i).
Proof. intros A B H;exact (clear_eq _ _ _ _ (aligned _ _ A B) H). Qed.
Lemma stable m n big a level : full a -> preserve a 416 m n ->
 deg m big a level->deg n big a level.
Proof.
 intros A B [L [D U]]. split;[exact L|].
 assert (P:forall i,i<13->(empty n big a i <-> empty m big a i)).
 { intros i H;apply same;[exact A|exact H|exact (at_slot _ _ _ _ A H B)]. }
 split;[intros i H;apply (proj2 (P i ltac:(lia))),D,H|].
 intros H K. apply (U H). apply (proj1 (P (level-1) ltac:(lia))),K.
Qed.
Lemma fall m big a len level high :
 degree m big a len level->level<=high->0<high->high<=len->
 (level<high <->empty m big a (high-1)).
Proof.
 intros [_ [B T]] H U V0. split;[intros K;apply B;lia|].
 intros K. destruct (N.eq_dec level high) as [-> | ];[contradiction (T ltac:(lia) K)|lia].
Qed.
