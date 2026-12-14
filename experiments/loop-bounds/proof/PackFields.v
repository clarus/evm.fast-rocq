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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord.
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

Definition ext := strlit "rec".
Definition br := strlit "br".
Definition node := strlit "rec2".
Definition cn := strlit "cn".
Definition array := strlit "arr".
Definition trio a b c := panSem.RStruct [V a;V b;V c].
Lemma shape v : shape_of v=Comb [One;One;One]->exists a b c,v=trio a b c.
Proof.
 destruct v as [w|vs|];try discriminate.
 destruct vs as [|[[w]| |] [|[[x]| |] [|[[y]| |] [|]]]];try discriminate;intros;exists w,x,y;reflexivity.
Qed.
Definition linear :=
 load ext (Seq (put ext 8 (lit 1)) (Seq (put ext 24 (ref array))
 (Seq (put ext 48 (ref pos)) (Seq (put ext 56 (ref lenkey))
 (Seq (put ext 64 (RField 0 (ref cn))) (Seq (put ext 72 (RField 1 (ref cn))) (finish ext))))))).
Definition forked :=
 load node (Seq (put node 8 (lit 2)) (Seq (put node 16 (ref br)) (Seq (put node 24 (ref array))
 (Seq (put node 32 (lit 0)) (Seq (put node 40 (lit 0))
 (Seq (put node 48 (ref pos)) (Seq (put node 56 (ref lenkey)) (finish node)))))))).
Ltac put_word val0 :=
 eapply index_write with (w:=val0);[lia|intros g L;unfold gives;cbn [eval ref lit OPT_MMAP];rewrite ?L;
 cbn [Meter.later set_var set_locals locals];try (rewrite FLOOKUP_UPDATE;destruct (decide _);[discriminate|]);
 first [reflexivity|assumption|match goal with H:CellVars.data _ cn _ |- _=>unfold CellVars.data in H;rewrite H;reflexivity end]|].
Ltac read_slot :=
 unfold tag; repeat (rewrite away by (first [assumption|lia]));apply at_slot.
Lemma line_ok s a b c d w x v t :
 proper s->pool s->has array a s->has pos b s->has lenkey c s->CellVars.data s cn (trio d w x)->
 run linear s (Some (panSem.Return v)) t->decoded s v t.
Proof.
 intros C P A B K Y E. refine (assemble s v t _ _ C P _ E). intros y u.
 put_word (W 1). put_word a. put_word b. put_word c. put_word d. put_word w.
 apply last. intro M. exists 3. apply extension. read_slot.
Qed.
Lemma node_ok s a b c d v t :
 proper s->pool s->has array a s->has pos b s->has lenkey c s->has br d s->fits d 176->
 run forked s (Some (panSem.Return v)) t->decoded s v t.
Proof.
 intros C P A B K D H E. refine (assemble s v t _ _ C P _ E). intros y u.
 put_word (W 2). put_word d. put_word a. put_word (W 0). put_word (W 0). put_word b. put_word c.
 apply last. intro M. exists (3*(16-0)). apply branch with (b:=d);[read_slot|read_slot|exact H|read_slot|lia].
Qed.
