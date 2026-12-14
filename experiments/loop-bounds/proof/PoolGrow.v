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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Syntax HeapFlow HeapTest Protected ScratchForty HeaderReturn HeapRoom HeapAddress BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix PoolGate PoolBlock.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
From InitE.InitE Require Import Parameters.
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (ks:list varname) (wide:bool*N) (e:exp 64) (i j k:N) (f:funname).
Import PoolRule.
Implicit Types (xs:list (exp 64)) (vs:list (v 64)) (kind:varkind).
Import PoolFacts.

Import PoolCheck.

Import PoolPrefix.
Import PoolGate.
Import PoolBlock.

Lemma unique s key a b :ptr (image s) key a->ptr (image s) key b->a=b.
Proof. unfold ptr;intros X Y;rewrite X in Y;injection Y;auto. Qed.
Lemma set_heap s t w wide : inv wide s->good_ptr wide w->globals t=globals s |+ (heap,V w)->inv wide t.
Proof.
 intros [_ H] A G. split.
 - exists w;split;[|assumption]. unfold HeapExact.heap,ScratchArena.here;rewrite G,FLOOKUP_UPDATE.
   destruct (decide _);[reflexivity|exfalso;apply n;reflexivity].
 - intro R;destruct (H R) as (a&b&B&C&Q). exists a,b. unfold ptr,Spine.cursor;cbn [image reg].
   rewrite G,!FLOOKUP_UPDATE. repeat destruct (decide _);try discriminate;auto.
Qed.
Lemma set_frame s t a b w :Spine.cursor s b->ptr (image s) frame a->
 edges w b->globals t=globals s |+ (frame,V w)->high t.
Proof.
 intros B A Q G. exists w,b;unfold ptr,Spine.cursor;cbn [image reg].
 rewrite G,!FLOOKUP_UPDATE. repeat destruct (decide _);try discriminate;try congruence;auto.
Qed.
Lemma set_scratch s t a b w :ptr (image s) frame a->Spine.cursor s b->
 edges a w->globals t=globals s |+ (arena,V w)->high t.
Proof.
 intros A B Q G. exists a,w;unfold ptr,Spine.cursor;cbn [image reg].
 rewrite G,!FLOOKUP_UPDATE. repeat destruct (decide _);try discriminate;
 try (exfalso;match goal with H:arena<>Spine.arena|-_=>apply H;reflexivity end);auto.

Qed.
Lemma heap_grows wide s r t w :proper s->inv wide s->has size w s->
 run (routine guestFn_alloc) s r t->inv wide t.
Proof.
 intros C J W E. pose proof (proj1 J) as [a [A [[L U] I]]].
 destruct (growing s heap (lit line) [lit 1] [lit 1] a (WordData.W line) w r t C A W
  (fun u _=>lit_ok u line) E) as [R|(K&O&G)];[exact (keep _ _ _ J R)|].
 refine (set_heap _ _ _ _ J _ G). rewrite natural in O by (pose proof Partition.bounded;unfold line;lia).
 split;[split;[pose proof (HeapRoom.bounds a w U K);lia|exact O]|].
 unfold HeapRoom.rounded;rewrite w2n_align;change (2^3) with 8;lia.
Qed.
Lemma ordered a b w :w2n a<=w2n b->w2n w<=w2n (word_sub b a)->w2n a+w2n w<=w2n b.
Proof.
 intros H K. rewrite word_sub_w2n in K;[lia|rewrite word_ls_w2n;apply N.leb_le;assumption].
Qed.
Lemma round a w :w2n a+w2n w<=limit->
 w2n a<=w2n (HeapRoom.rounded a w) /\ w2n (HeapRoom.rounded a w) mod 8=0.
Proof.
 intros T;unfold HeapRoom.rounded;rewrite w2n_align. change (2^3) with 8. unfold limit in T.
 rewrite !after_add;[change (w2n (W 7)) with 7;lia|change (w2n (W 7)) with 7;unfold ReachGuard.last;lia|].
 rewrite after_add by (change (w2n (W 7)) with 7;unfold ReachGuard.last;lia).
 change (w2n (W 7)) with 7;unfold ReachGuard.last;lia.
Qed.
Lemma frame_grows s r t w :proper s->high s->has size w s->
 run (routine guestFn_frame_mem_alloc) s r t->high t.
Proof.
 intros C H W E. pose proof H as (a&b&A&B&[J [M [D K]]]).
 assert (Y:forall u,globals u=globals s->gives u (Var Global arena) b).
 { intros u V0;unfold gives;cbn [eval];rewrite V0;exact B. }
 destruct (growing s frame (Var Global arena) [lit 6] [lit 6] a b w _ _ C A W Y E) as [R|(F&O&G)].
 - unfold high,ptr,Spine.cursor in *;cbn [image reg] in *;rewrite R;exact H.
 - pose proof (ordered a b w (proj2 J) F).
   pose proof (round a w ltac:(lia)). refine (set_frame s t a b _ B A _ G). unfold edges;lia.
Qed.
Lemma scratch_drops s r t w :proper s->high s->has size w s->
 run (routine guestFn_scratch_alloc) s r t->high t.
Proof.
 intros C H W E. pose proof H as (a&b&A&B&[J [M [D K]]]).
 destruct (scratch s b a w _ _ C A B W E) as [R|(F&O&G)].
 - unfold high,ptr,Spine.cursor in *;cbn [image reg] in *;rewrite R;exact H.
 - pose proof (ordered a b w (proj2 J) F).
   pose proof (Scratch.room b (w2n w) ltac:(lia)). refine (set_scratch s t a b _ A B _ G). unfold edges;lia.
Qed.
