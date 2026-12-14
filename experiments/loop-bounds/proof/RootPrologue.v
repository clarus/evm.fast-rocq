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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode RootPrefix StartResult Epilogue NoEvmErr DigitsScope SafeCall RootRollback PrologueCode OnlyEvm RootFlow .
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

Definition test arg (es:list (exp 64)) := Seq (If arg (issue PrologueCode.start es) Skip) (panLang.Return (lit 1)).
Lemma native_branch Q n arg es:native Q n PrologueCode.start->
 path Q n (prepared Q n) (test arg es).
Proof.
 intros M s f r t P H W E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[B U]|(h&U&V0)].
 - destruct (FrameFields.fork _ _ _ _ _ _ U) as (w0&_&L).
   destruct (negb _);[|contradiction (B (proj1 (LoopCases.skip _ _ _ L)))].
   destruct (Unpack.direct (Some None) _ _ _ _ _ P L) as (u&z0&(vs&G&F)&K).
   destruct K as [(v&->&[D _])|(X&<-&->)];[contradiction|].
   destruct r as [[| | | | |eid v| ]|];try contradiction.
   intros ->. exact (proj2 (M s vs u f P H) v F).
 - destruct (LoopCases.ret _ _ _ _ _ (lit_ok h 1) V0) as [-> ->].
   split;[discriminate|]. intros v _ _.
   destruct (FrameFields.fork _ _ _ _ _ _ U) as (w0&_&L). destruct (negb _).
   + destruct (FrameCall.regular _ _ _ _ P L) as (vs&u&G&F&->).
     exact (proj1 (M s vs u f P H) F).
   + destruct (LoopCases.skip _ _ _ L) as [_ ->]. exact (discharge _ _ _ _ H).
Qed.
Definition helpers Q n:=preserve Q n PrologueCode.move /\ preserve Q n PrologueCode.emit /\ native Q n PrologueCode.start.
Theorem verified Q n:helpers Q n->path Q n (prepared Q n) (routine guestFn_frame_prologue).
Proof.
 intros (A&B&C). cbn [routine guestFn_frame_prologue panLang.body].
 apply RootFlow.sequence;[apply RootFlow.skip|apply RootFlow.dec].
 apply RootFlow.sequence.
 - apply RootFlow.choose;[|apply RootFlow.skip].
   apply RootFlow.dec. apply RootFlow.bind;[left;reflexivity|reflexivity|].
   apply RootFlow.choose;[|apply RootFlow.skip].
   apply RootFlow.sequence;[apply RootFlow.call;[exact OnlyEvm.move_safe|exact A]|].
   apply RootFlow.bind;[right;left;reflexivity|reflexivity|].
   apply RootFlow.choose;[|apply RootFlow.skip]. apply RootFlow.call;[|exact B].
   apply PrologueCode.known;do 3 right;left;reflexivity.
 - apply RootFlow.dec. apply RootFlow.sequence.
   + apply RootFlow.choose;[|apply RootFlow.skip].
     apply RootFlow.bind;[do 2 right;left;reflexivity|reflexivity|].
     apply RootFlow.choose;[apply native_branch,C|apply RootFlow.skip].
   + apply RootFlow.sequence;[apply RootFlow.skip|apply RootFlow.leave].
Qed.
