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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields Leaves DecodePath DecodeCredit DecodePush Columns DecodeResolve DecodePop DecodeClose BranchAdvance BranchValue DecodeReturn WitnessStep.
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

Import DecodeCredit.

Import Columns.
Import DecodePop.

Import BranchAdvance.


Import WitnessStep.

Definition limit :=50*capacity 88+2.
Definition sites := [(loop,limit)].
Definition initial :=forall s,live owner s->pool s.
Definition start := Dec top One (lit 0) (Dec answer One (lit 0)
 (Dec (strlit "cur_p") One (ref pos) (Dec (strlit "cur_n") One (ref lenkey)
 (Dec mode One (lit 1) (Dec slot One (lit 0) (Dec go One (lit 1)
 (Seq loop (panLang.Return (ref answer))))))))).
Lemma shape :owner=start.
Proof. reflexivity. Qed.
Lemma allowance :Allowances.cap sites (While guard step)=Some limit.
Proof. vm_compute;reflexivity. Qed.
Lemma covered :LexicalPlan.complete sites owner=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma ready s :pool s->has mode (W 1) s->has top (W 0) s->Lexical.scan sites loop s.
Proof.
 intros P M T L;split;[|intros;apply Lexical.quiet;vm_compute;reflexivity].
 intros n B fuel. rewrite allowance in B. injection B as <-.
 assert (I:state_ok s (W 0) 0 1).
 { split;[exact P|split;[split;[constructor|auto]|split;[exact T|split;[exact M|right;left;reflexivity]]]]. }
 apply (N.le_trans _ _ _ (meter s _ _ _ fuel (Seen.ok _ _ L) I)).
 pose proof (Spine.cap 88 s ltac:(unfold pitch;lia));unfold credit,limit;lia.
Qed.
Lemma checked :initial->LexicalScan.checked sites owner.
Proof.
 intros H s L. specialize (H s L). rewrite shape.
 intros v0 V0 _ v1 V1 _ x X _ y Y _ v2 V2 _ v3 V3 _ v4 V4 _.
 injection V0 as <-;injection V2 as <-. split;[|intros;exact Logic.I].
 apply ready;[exact H| |].
 - do 2 (apply FrameFields.other;[discriminate|]);apply WordData.local.
 - do 6 (apply FrameFields.other;[discriminate|]);apply WordData.local.
Qed.
Theorem cost :initial->times Allowances.witness limit.
Proof.
 intros D. exact (LexicalScan.attained _ _ _ _ (LexicalPlan.run _ _ covered (checked D)) allowance).
Qed.
Eval vm_compute in (capacity 88,limit).
