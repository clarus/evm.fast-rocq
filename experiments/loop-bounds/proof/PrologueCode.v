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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode RootPrefix StartResult Epilogue NoEvmErr DigitsScope SafeCall RootRollback .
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

Definition move :=strlit "move_ether".
Definition emit :=strlit "emit_transfer_log".
Definition index :=strlit "precompile_index".
Definition start :=strlit "run_precompile".
Definition same :=strlit "memeq".
Definition check :=strlit "u256_is_zero".
Definition pure :=[check;same;strlit "is_zero_bytes";index].
Definition calls := WorldFlow.extend WorldFlow.start pure.
Lemma identical :WorldFlow.valid Logic.eq calls.
Proof.
 refine (WorldFlow.checked Logic.eq DigitsScope.order _ _ (WorldFlow.initial Logic.eq) _).
 vm_cast_no_check (eq_refl true).
Qed.
Lemma no_writes id vs s val t:HeapTest.marked calls id=true->proper s->
 from s id vs (Some (panSem.Return val)) t->image s=image t.
Proof.
 intros M A (p&l&ret0&F&E&_).
 exact (identical _ M _ _ _ _ F (Meter.entry s l) _ _ A (proj1 E)).
Qed.
Definition list0 :=[check;same;index;emit].
Lemma safe :List.forallb NoEvmErr.table list0=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma known id:List.In id list0->NoEvmErr.safe id.
Proof. intros M. apply NoEvmErr.pool. exact (proj1 (List.forallb_forall _ _) safe _ M). Qed.
Definition prepared Q n f m:=joined Q m f /\ RootClose.zero m /\ weight m f<n.
Definition settled m:=exists f,chain m f [] /\ RootClose.zero m.
Definition before Q n:=forall m f,RootPrefix.saved m f->prepared Q n f m.
Definition preserve Q n id:=forall s vs t f,proper s->prepared Q n f (image s)->
 FrameCall.returns s id vs t->prepared Q n f (image t).
Definition native Q n id:=forall s vs t f,proper s->prepared Q n f (image s)->
 (FrameCall.returns s id vs t->settled (image t)) /\
 (forall err,fails s id vs err t->joined Q (image t) f).
Lemma discharge Q n f m:prepared Q n f m->settled m.
Proof. intros [[H _] [U _]]. exists f;auto. Qed.
