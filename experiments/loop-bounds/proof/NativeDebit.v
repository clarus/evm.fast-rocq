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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode RootPrefix StartResult Epilogue NoEvmErr DigitsScope SafeCall RootRollback PrologueCode OnlyEvm RootFlow RootPrologue RootStart CoreWrites ChargeGas NativePath .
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

Lemma step Q n es p s f r t:proper s->prepared Q n f (image s)->Trap.relevant r->
 Completion.run (Seq (issue GradeTable.charge es) p) s r t->
 (forall u,proper u->valid f (image u)->locals u=locals s->
  Completion.run p u r t->post Q valid f r (image t))->post Q valid f r (image t).
Proof.
 intros P [[C X] [Z _]] W E K.
 destruct (Unpack.separate _ _ _ _ _ E) as [[B U]|(h&U&V0)].
 - destruct (Unpack.direct (Some None) _ _ _ _ _ P U) as (u&z0&(vs&G&F)&R).
   destruct R as [(v&->&[D _])|(Y&<-&->)];[contradiction|].
   destruct (CoreWrites.actual_charge _ _ _ _ F) as [w ->].
   pose proof (ChargeGas.effect s _ w _ _ (proj1 (proj1 C)) F) as M.
   change (post Q valid f r (image u)). remember (image u) as m1. destruct M;[intros _;split;assumption|contradiction].
 - destruct (FrameCall.regular _ _ _ _ P U) as (vs&u&G&[v F]&->).
   refine (K _ (outcome_ok _ _ _ _ P U) _ eq_refl V0).
   destruct (CoreWrites.actual_charge _ _ _ _ F) as [w ->].
   pose proof (ChargeGas.effect s _ w _ _ (proj1 (proj1 C)) F) as M.
   change (valid f (image u)). remember (image u) as m1.
   inversion M;subst. unfold charged. apply NativePath.change;try lia.
   apply NativePath.change;try lia. split;assumption.
Qed.
