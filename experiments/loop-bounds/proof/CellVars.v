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

Definition data s key v := FLOOKUP (locals s) key=Some v.
Lemma put s key v : data (set_var key v s) key v.
Proof.
 unfold data;cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma other s key otherkey v val : key<>otherkey->data s key v->data (set_var otherkey val s) key v.
Proof.
 intros D X. unfold data in *;cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma save s t key otherkey v : key<>otherkey->data t key v->data (restore otherkey s t) key v.
Proof.
 intros D X. unfold data in *;cbn [restore set_locals locals]. rewrite FLOOKUP_pan_res_var_thm. destruct (decide _);congruence.
Qed.
Lemma field s key v : data s key v->eval s (ref key)=Some v.
Proof. exact (fun H=>H). Qed.
Definition apart (keys:list varname) s t :=
 forall key,~In key keys ->FLOOKUP (locals t) key=FLOOKUP (locals s) key.
Lemma except s t keys key w : apart keys s t->~In key keys ->has key w s ->has key w t.
Proof. unfold has. intros M K X. rewrite (M key K);exact X. Qed.
Lemma value s t keys key v : apart keys s t->~In key keys ->data s key v->data t key v.
Proof. unfold data. intros M K X. rewrite (M key K);exact X. Qed.
Lemma same s t keys : locals t=locals s ->apart keys s t.
Proof. unfold apart;intros H key _;rewrite H;reflexivity. Qed.
Lemma join keys s t u : apart keys s t->apart keys t u->apart keys s u.
Proof. intros A B key H;rewrite (B key H);apply A,H. Qed.
Lemma under keys key s t v : In key keys->apart keys s t->apart keys s (set_var key v t).
Proof.
 intros X H var0 Y;cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE.
 destruct (decide _);[subst;contradiction|apply H,Y].
Qed.
Lemma close keys key s t u v : apart keys (set_var key v s) t ->locals u=locals t ->
 apart keys s (restore key s u).
Proof.
 intros M H var0 Y. cbn [restore set_locals locals]. rewrite FLOOKUP_pan_res_var_thm,H,(M var0 Y).
 cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE. repeat destruct (decide _);congruence.
Qed.
Lemma enter keys key s t u v : apart keys (Meter.later s key v u) t ->
 apart keys s (restore key s t).
Proof. intros M. exact (close keys key s t t v M eq_refl). Qed.
Lemma read_set s t key w : has key w s->locals t=locals s->has key w t.
Proof. unfold has;intros A B;rewrite B;exact A. Qed.
Lemma later s u otherkey key v w : key<>otherkey->has key w s->has key w (Meter.later s otherkey v u).
Proof. intros D X. apply FrameFields.other;[exact D|exact X]. Qed.
Definition address key expr := Op Add [ref key;Panop Mul [expr;lit 32]].
Lemma addr s key expr a i : has key a s -> gives s expr (W i)->gives s (address key expr) (loc a i).
Proof.
 intros X H. exact (WordData.add _ _ _ _ _ (var _ _ _ X) (LastDigit.mul _ _ _ 32 H)).
Qed.
Lemma endian s name args r t : from s name args r t->be t=be s.
Proof. intros (p&l&ret0&L&E&T). exact (ByteView.order _ _ _ _ E). Qed.
