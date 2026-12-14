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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence FillCode SafeWord FillStore FillSearch.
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
Import TrieSilence.
Import FillCode.
Import SafeWord Spine.
Import FillStore.
Import FillSearch.

Lemma returned key sh f args p s vs v u : live (DecCall key sh f args p) s->
 OPT_MMAP (eval s) args=Some vs->from s f vs (Some (panSem.Return v)) u ->
 live p (Meter.later s key v u).
Proof.
 intros L A (q&l&ret0&B&[J T]&_). pose proof (Seen.ok _ _ L) as C.
 destruct (Seen.exact_run _ _ L) as (r&t&E&H).
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite <- (proj1 C) in B. rewrite A,B in E. destruct (clock s=?0) eqn:Z;[reject E|].
 rewrite fix_clock_evaluate in E. fold (Meter.entry s l) in E. rewrite J in E.
 destruct (_ && _)%bool eqn:G;[|reject E].
 exact (Successor.next _ _ _ _ L (Seen.resume _ _ _ _ _ _ _ _ _ _ _ _ A B Z J G)).
Qed.
Lemma node_word s t : proper s->run (FillCode.begin fr node) s None t->named node s.
Proof.
 intros C E. destruct (FrameCall.regular _ _ _ _ C E) as (vs&u&A&(v&p&l&ret0&B&J&K)&T).
 cbn [OPT_MMAP] in A. destruct (eval s (ref fr)) as [x|];[|discriminate A].
 destruct (eval s (ref node)) as [y|] eqn:Y;[|discriminate A]. injection A as <-.
 unfold lookup_code in B. rewrite code__node_rlp_begin in B.
 cbn [binding guestFn__node_rlp_begin] in B. destruct (_ && _)%bool eqn:G in B;[|discriminate B].
 apply Bool.andb_true_iff in G as [_ M];apply bool_decide_spec in M. cbn [params] in M.
 assert (F:shape_of y=One).
 { repeat match goal with D:list.LIST_REL _ (_::_) _ |- _=> inversion D;clear D;subst end.
   cbn [snd] in *;congruence. }
 destruct y as [[a]| | ];try discriminate F. exists a;exact Y.
Qed.
Lemma stores s a t u h : has fr a s ->cursor s a ->mapped a ->
 live (put fr 8 (ref node)) s->run (put fr 8 (ref node)) s None t->
 live (put fr 16 (lit 0)) t->run (put fr 16 (lit 0)) t None u->
 live (FillCode.begin fr node) u->run (FillCode.begin fr node) u None h ->
 preserved 48 s u /\ has fr a h.
Proof.
 intros A B M L J K H N E.
 destruct (node_word _ _ (Seen.ok _ _ N) E) as [w W].
 pose proof (proj2 (TableTrace.preserves (put fr 8 (ref node)) eq_refl _ _ _ J)) as S.
 pose proof (proj2 (TableTrace.preserves (put fr 16 (lit 0)) eq_refl _ _ _ H)) as T.
 assert (Y:has node w s) by (unfold has in *;rewrite T,S in W;assumption).
 destruct (SpineWrite.store fr 8 (ref node) s a w _ _ (Seen.ok _ _ L) A Y J) as [_ [_ R]].
 pose proof (SpineWrite.kept 48 8 _ _ _ _ ltac:(unfold pitch;lia) ltac:(lia) B M R) as F.
 pose proof (CellVars.read_set _ _ _ _ A S) as X.
 destruct (SpineWrite.store fr 16 (lit 0) _ _ _ _ _ (Seen.ok _ _ K) X (lit_ok t 0) H) as [_ [_ G]].
 assert (U:cursor t a) by (unfold cursor;rewrite (proj1 F);exact B).
 split.
 - exact (Spine.trans _ _ _ _ F (SpineWrite.kept 48 16 _ _ _ _ ltac:(unfold pitch;lia) ltac:(lia) U M G)).
 - destruct (FrameCall.regular _ _ _ _ (Seen.ok _ _ N) E) as (vs&j&_&_&->).
   exact (CellVars.read_set _ _ _ _ X T).
Qed.
