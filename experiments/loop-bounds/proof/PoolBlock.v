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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix PoolGate.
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

Definition preserved s t :=FLOOKUP (globals t) heap=FLOOKUP (globals s) heap.
Definition silent p :=forall s r t,proper s->run p s r t->preserved s t.
Lemma dec key sh e p :silent p->silent (Dec key sh e p).
Proof.
 intros M s r t C E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&G&->).
 exact (M (set_var key v s) _ _ C G).
Qed.
Lemma protect e xs p :silent p->silent (Seq (If e (FrameCode.issue trap xs) Skip) p).
Proof.
 intros M s r t C E. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&G)];
 destruct (FrameFields.fork _ _ _ _ _ _ Y) as (w&_&U);destruct (negb _).
 - unfold preserved;rewrite (proj1 (trapped s _ _ _ C U));reflexivity.
 - contradiction (W (proj1 (LoopCases.skip _ _ _ U))).
 - exfalso;exact (proj2 (trapped s _ _ _ C U) eq_refl).
 - destruct (LoopCases.skip _ _ _ U) as [_ ->];exact (M _ _ _ C G).
Qed.
Lemma set key e (arg:exp 64) :key<>heap->silent (Seq (Assign Global key e) (panLang.Return arg)).
Proof.
 intros N s r t C E. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&G)].
 - destruct Y as [Y H]. rewrite evaluate_unfold in Y;cbn [evaluate_body] in Y.
   destruct (eval s e);[|reject Y]. destruct (is_valid_value _ _ _ _);[|reject Y]. injection Y as R T;congruence.
 - destruct Y as [Y H]. rewrite evaluate_unfold in Y;cbn [evaluate_body] in Y.
   destruct (eval s e);[|reject Y]. destruct (is_valid_value _ _ _ _);[|reject Y]. injection Y as <-.
   destruct (Unpack.leave _ _ _ _ G) as (z&_&_&->).
   unfold preserved;cbn [empty_locals set_locals set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
Lemma for_frame : silent (routine guestFn_frame_mem_alloc).
Proof. cbn [routine guestFn_frame_mem_alloc panLang.body]. apply dec,protect,dec,protect,set;discriminate. Qed.
Lemma for_scratch :silent (routine guestFn_scratch_alloc).
Proof. cbn [routine guestFn_scratch_alloc panLang.body]. apply dec,protect,dec,protect,set;discriminate. Qed.
Lemma still wide s t :preserved s t->heap_ok wide s->heap_ok wide t.
Proof.
 intros H [w [X J]]. exists w;split;[unfold HeapExact.heap,ScratchArena.here;unfold preserved,heap in H;rewrite H;exact X|exact J].
Qed.
Definition lower := Var Global frame :exp 64.
Lemma scratch s b a w r t :proper s->ptr (image s) frame a->Spine.cursor s b->has size w s->
 run (routine guestFn_scratch_alloc) s r t->
 globals t=globals s \/ (w2n w<=w2n (word_sub b a) /\
 w2n a<=w2n (Scratch.fresh b (w2n w)) /\ globals t=globals s |+ (arena,V (Scratch.fresh b (w2n w)))).
Proof.
 intros C A B W E. cbn [routine guestFn_scratch_alloc panLang.body] in E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (B:gives s (Var Global arena) b) E) as (u&G&->).
 set (g:=set_var old (V b) s) in *.
 assert (Y:has old b g) by apply WordData.local.
 assert (N:has size w g) by (apply FrameFields.other;[discriminate|assumption]).
 destruct (opened g _ (ref size) [lit 7] _ _ w _ _ C (WordData.sub _ _ _ _ _ (var _ _ _ Y) (A:gives g lower a)) N G) as [Z|[I H]];[left;exact Z|].
 assert (R:has size (WordData.W (w2n w)) g) by (rewrite id_n;assumption).
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (Scratch.positioned g b (w2n w) Y R) H) as (h&J&->).
 set (j:=set_var fresh (V (Scratch.fresh b (w2n w))) g) in *.
 assert (X:has fresh (Scratch.fresh b (w2n w)) j) by apply WordData.local.
 destruct (opened j (ref fresh) lower [lit 7] _ _ _ _ _ C X A J) as [Z|[O T]];[left;exact Z|].
 right;split;[exact I|split;[exact O|exact (write j arena (ref fresh) _ _ _ _ X T)]].
Qed.
