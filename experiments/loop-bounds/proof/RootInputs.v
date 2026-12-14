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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO HeaderReturn HeapRoom HeapFlow HeapTest Protected Carried BlockCode Subfields .
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode RootPrefix StartResult Epilogue NoEvmErr DigitsScope SafeCall RootRollback PrologueCode OnlyEvm RootFlow RootPrologue RootStart CoreWrites ChargeGas NativePath IdentityPre NativeDispatch FrameCongruence.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Import Lexical.
Import LexicalScan.
Import FrameCode FrameFields FrameChain FrameStore FrameCall Completion.
Implicit Types (m:World) (f g:Pair) (fs:list Pair) (Q:World->list Pair->Prop) (K:World->Prop).
Implicit Types (n k i j:N) (x y:word 64).



From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields WordData.
Implicit Types (key:varname) (vs:list (v 64)) (id:funname).
Import ArenaOrder.


Import NewPointer.


Import OpenCode.

Import FrameCode FrameFields Completion FrameCall FrameCode.

Import FrameCode FrameStore FrameFields WordData FrameChain FrameCall.
Implicit Types (val:panSem.v 64) (flag:option (panSem.result 64)) (otherworld:World) (arg:exp 64).
Import RootRollback.
Import PrologueCode.
Import RootFlow.
Import RootPrologue.
Import ChargeGas.
Implicit Types (es:list (exp 64)) (out:Pair->World->Prop).
Import NativePath.

(** Facts prior to the write of the snapshot token to the continuation.
    The gas cap is only needed for the tighter record target. *)
Definition clean :=forall m f,RootPrefix.prepared f m->read m (exec f) 160=W 0.
Definition limit bound:=forall m f,RootPrefix.prepared f m->FrameChain.gas m f<=bound.
Definition invariant Q:=forall m f,RootPrefix.saved m f->Q m [f].
Definition transfers Q n:=preserve Q n PrologueCode.move /\ preserve Q n PrologueCode.emit /\
 List.Forall (native Q n) NativeDispatch.pending.
Definition rules Q n :=RootPrefix.preserved /\ clean /\ invariant Q /\ transfers Q n.
Lemma separated m f:RootPrefix.preserved->RootPrefix.prepared f m->FrameChain.separate f.
Proof.
 intros M A. pose proof (proj1 (proj2 (RootPrefix.same _ _ M A))) as D. inversion D;assumption.
Qed.
Lemma no_error m f:RootPrefix.preserved->clean->RootPrefix.saved m f->RootClose.zero m.
Proof.
 intros M A (m0&w&H&->). exists (exec f). split.
 - exact (proj1 (proj1 (RootPrefix.same _ _ M H))).
 - rewrite (FrameCongruence.ev_stable _ _ _ _ _ (separated _ _ M H)) by lia. exact (A _ _ H).
Qed.
Theorem enough n (bound:N):bound+2<n->RootPrefix.preserved->limit bound->RootStart.allowance n.
Proof.
 intros B M A. apply RootStart.gas. intros m f (m0&w&H&->).
 specialize (A _ _ H). pose proof (separated _ _ M H) as S.
 unfold FrameChain.gas in *. rewrite !FrameCongruence.ev_stable by (try exact S;lia). lia.
Qed.
Theorem start Q n:rules Q n->RootStart.allowance n->RootStart.rules Q n.
Proof.
 intros (P&A&M&X&Y&Z) F. split;[exact P|]. split.
 - intros m f H. split;[split;[exact (RootPrefix.recorded _ _ P H)|exact (M _ _ H)]|].
   split;[exact (no_error _ _ P A H)|exact (F _ _ H)].
 - split;[exact X|split;[exact Y|exact (NativeDispatch.checked _ _ Z)]].
Qed.
