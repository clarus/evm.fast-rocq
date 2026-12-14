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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode.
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
Import FrameFields WordData.
Implicit Types (e:exp 64) (i j k:N).
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (stk l:list (word 64)) (fuel:nat).
Import Spine.
Import SpineAlloc.
Import SpineWrite.
Implicit Types (ks:list varname) (strict:bool).
Import SpineStep.
Import SpineFlow.
Import SpinePush.
Import SpineLoop.
Import SpineBound.

Definition node := strlit "node".
Definition safe f := forall s vs v t,proper s->from s f vs (Some (panSem.Return v)) t->
 Stationary.outside t=Stationary.outside s.
Lemma use k f : safe f->forall s vs v t,proper s->from s f vs (Some (panSem.Return v)) t->preserved k s t.
Proof.
 intros M s vs v t C E. pose proof (M _ _ _ _ C E) as H.
 split;[exact (f_equal (fun v=>FLOOKUP (globals v) arena) H)|].
 intros a A;rewrite (Stationary.memory_eq _ _ H);reflexivity.
Qed.
Lemma no_fail : safe (strlit "mpt_fail").
Proof.
 intros s vs v t C (p&l&ret0&L&E&_).
 unfold lookup_code in L;rewrite code_mpt_fail in L.
 cbn [binding guestFn_mpt_fail] in L.
 destruct (_ && _)%bool;[|discriminate L].
 injection L as H U V;subst p. cbn [routine guestFn_mpt_fail body] in E.
 exfalso. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&_)];
 exact (HeapFlow.raise _ _ _ _ _ (proj1 Y) Logic.I).
Qed.
Lemma minimum : safe (strlit "min").
Proof. intros s vs v t C E. exact (Stationary.invoke _ _ code_min eq_refl _ _ _ _ E). Qed.
Lemma memeq : safe (strlit "memeq").
Proof. intros s vs v t C E. exact (Stationary.compare _ _ _ _ E). Qed.
Lemma needs : safe (strlit "_node_needs_rlp").
Proof. intros s vs v t C E. exact (Stationary.invoke _ _ code__node_needs_rlp eq_refl _ _ _ _ E). Qed.
Lemma prefix : safe (strlit "common_prefix_length").
Proof.
 intros s vs v t C (p&l&ret0&L&E&_).
 unfold lookup_code in L;rewrite code_common_prefix_length in L. cbn [binding guestFn_common_prefix_length] in L.
 destruct (_ && _)%bool;[|discriminate L].
 injection L as H U V;subst p. cbn [routine guestFn_common_prefix_length body] in E.
 match type of E with run _ ?g _ _ =>
 destruct (binding_run _ _ _ _ _ _ _ _ (C:proper g) E) as
 (u&z&(args&_&B)&[(x&h&->&_&J&->)|(X&Y&_)]) end.
 - match type of J with run ?q _ _ _ =>
   exact (eq_trans (Stationary.test q eq_refl _ _ _ J) (minimum (Meter.entry s l) _ _ _ C B)) end.
 - subst z;contradiction.
Qed.
Lemma issued k f args : safe f->protects k (FrameCode.issue f args).
Proof.
 intros M s t L H. pose proof (Seen.ok _ _ L) as C.
 destruct (FrameCall.regular _ _ _ _ C H) as (vs&u&_&(v&B)&->).
 exact (use k _ M s vs v u C B).
Qed.
