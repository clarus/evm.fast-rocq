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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice HeaderReturn HeapRoom HeapAddress LastDigit Triple.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields.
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
Import FrameFields Completion Unpack WordData Spine.
Implicit Types (g worldB:World) (f:funname) (R:WorldFlow.relation).
Import Borrow Spine SpineWrite.
Import Borrow Spine SpineWrite WordData.
Import BorrowWrite Borrow.
Import BorrowPush.
Import BorrowStep.
Import BorrowLoop.
Import BorrowMark.
Import Borrow FrameFields Completion Unpack WordData Spine SpineWrite.
Implicit Types (len low off:N).
Import Partition.
Import Partition.
Implicit Types (keys:list varname).
Import Partition LowerWrite.
Import Partition.
Import Terminal.
Import Parsing.
Import ArrayWalk.
Implicit Types (cost bound height:N).
Import DecodeStack.
Import PackRecord.
Import PackFields.

Definition leafkey := strlit "lf".
Definition leafcode args := DecCall leafkey One (strlit "node_new_leaf") args
 (Seq (put leafkey 8 (ref pos)) (Seq (put leafkey 16 (ref lenkey))
   (panLang.Return (panLang.RStruct [lit 0;ref leafkey])))).
Lemma put_both s t key a b c e (f:exp 64) p r : viable r->pool s->fits a 32->
 has key a s->gives s e b->(forall u,locals u=locals s->gives u f c)->
 run (Seq (put key 8 e) (Seq (put key 16 f) p)) s r t->
 exists u,stable s u /\ locals u=locals s /\ run p u r t.
Proof.
 intros O P M H U Y E. destruct (LowerWrite.after _ _ _ _ _ E eq_refl O) as (h&G&J).
 destruct (LowerWrite.after _ _ _ _ _ J eq_refl O) as (u&B&D). unfold fits in M.
 destruct (LowerWrite.field s key a 8 _ _ _ P ltac:(lia) H U G) as [R A].
 destruct (LowerWrite.field h key a 16 _ _ _ (proj1 R) ltac:(lia)
 (CellVars.read_set s h _ _ H A) (Y h A) B) as [S F].
 exists u. split;[exact (Partition.chain _ _ _ R S)|split;[congruence|exact D]].
Qed.
Lemma on_leaf s a b args v t : proper s->pool s->has pos a s->has lenkey b s->
 run (leafcode args) s (Some (panSem.Return v)) t ->decoded s v t.
Proof.
 intros C P A B E. destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&y&u&h&F&G&Y&J&->).
 destruct (NewNode.leaf _ _ _ _ C P G) as (d&->&[D _]&T).
 set (g:=Meter.later s leafkey (V d) u) in *.
 assert (M:fits d 32) by (unfold fits;lia).
 assert (K:has leafkey d g) by apply WordData.local.
 destruct (put_both g h leafkey d a b (ref pos) (ref lenkey) _ (Some (panSem.Return v)) Logic.I
  (proj1 T) M K (CellVars.later s u leafkey pos _ _ ltac:(discriminate) A)
   (fun u0 L=>CellVars.read_set g u0 _ _ (CellVars.later s u leafkey lenkey _ _ ltac:(discriminate) B) L) J)
   as (w&R&Q&H).
 assert (Z:eval w (panLang.RStruct [lit 0;ref leafkey])=Some (pair (W 0) d)).
 { cbn [eval OPT_MMAP lit ref];rewrite Q,K;reflexivity. }
 destruct (LoopCases.ret _ _ _ _ _ Z H) as [W ->]. injection W as ->.
 left;exists d;split;[reflexivity|split;[exact M|exact (Partition.chain s g w T R)]].
Qed.
Definition branchcode := DecCall br One (strlit "node_new_branch") [] forked.
Lemma on_branch s a b c v t : proper s->pool s->has pos a s->has lenkey b s->has array c s->
 run branchcode s (Some (panSem.Return v)) t->decoded s v t.
Proof.
 intros C P A B X E. destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&y&u&h&F&G&Y&J&->).
 destruct (NewNode.branch _ _ _ _ C P G) as (d&->&[D _]&T).
 set (g:=Meter.later s br (V d) u) in *.
 exact (before s g _ h T (node_ok g c a b d v h (from_end s _ _ _ _ C G) (proj1 T)
  (CellVars.later s u br array _ _ ltac:(discriminate) X)
  (CellVars.later s u br pos _ _ ltac:(discriminate) A)
  (CellVars.later s u br lenkey _ _ ltac:(discriminate) B) (WordData.local _ _ _) D J)).
Qed.
Definition leaf args e failargs args0 :=
 DecCall (strlit "vi") Quartet.four (strlit "rlp_item") args
  (Seq (If e (fault failargs) Skip) (leafcode args0)).
Lemma on_value s a b args e failargs args0 v t :proper s->pool s->has pos a s->has lenkey b s->
 run (leaf args e failargs args0) s (Some (panSem.Return v)) t->decoded s v t.
Proof.
 intros C P A B E. destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&y&u&h&F&G&Y&J&->).
 pose proof (Partition.read (strlit "rlp_item") vs s y u eq_refl C P G) as T.
 set (g:=Meter.later s (strlit "vi") y u) in *.
 pose proof (from_end s _ _ _ _ C G) as D.
 exact (before s g _ h T (on_leaf g a b _ _ _ D (proj1 T)
  (CellVars.later s u (strlit "vi") pos _ _ ltac:(discriminate) A)
  (CellVars.later s u (strlit "vi") lenkey _ _ ltac:(discriminate) B)
  (Terminal.guard g _ _ _ (Some (panSem.Return v)) _ D Logic.I J))).
Qed.
