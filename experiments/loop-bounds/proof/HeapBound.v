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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix PoolGate PoolBlock PoolGrow PoolRelease PoolReach PoolAll TableCode Terminal DispatchCount HeapFloor HeapMeter HeapStep HeapTables HeapFresh HeapTx HeapTurns .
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
Import PoolGrow.
Import PoolRelease.
Import PoolAll.
Implicit Types (n m d:N).
Import HeapFloor.
Import HeapFloor.
Import HeapStep.
Import HeapTables.
Import HeapFresh.
Import HeapTx.
Import HeapTurns.

Definition count s:=1+(PoolRule.line-level s)/bytes.
Definition limit:=1+(PoolRule.line-Mapped.lo)/bytes.
Lemma ordinary :PoolReach.ordinary (While test row).
Proof. split;[unfold Reduced.entry;discriminate|split;[discriminate|reflexivity]]. Qed.
Lemma falls :Population.drops test row count.
Proof.
 intros s U G. split;[unfold count;lia|]. intros r t E H.
 pose proof (Successor.next _ _ _ _ U (Seen.body _ _ _ G)) as Y.
 assert (S:stays r) by (destruct r as [[]|];try discriminate;exact Logic.I).
 pose proof (HeapFloor.own _ _ (regular _ _ ordinary U)) as R.
 destruct (HeapFloor.span _ _ (HeapTurns.kept _ _ _ Y (ends _ _ _ _ Y E) S (level s) R)) as [B C].
 unfold count,bytes in *;lia.
Qed.
Theorem transactions :times DispatchCount.block limit.
Proof.
 rewrite block. intros s U fuel.
 eapply N.le_trans;[exact (Population.decreasing _ _ _ falls _ _ U)|].
 pose proof (HeapFloor.span _ _ (regular _ _ ordinary U)).
 unfold count,limit,bytes. lia.
Qed.
Lemma numeric: limit=11440.
Proof. vm_compute;reflexivity. Qed.
