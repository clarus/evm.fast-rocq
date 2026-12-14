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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances DigitMemory HeapRoom .
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact LoadTemp PushData OpcodeRange OpcodeTree LoadMap MemoryRule MemoryWrite IssueCharge StoreOpcode EndFrame EndOpcode CopyOpcode MemoryMap Store256 StoreBytes SafeCall PaintEffect PaintCode PaintLoop PaintWord LowerWrite KeySpace Transient StorageMap OnlyEvm ReadOnly CellVars WorldFlow DigitsScope ScalarGlobal MaskEffect AccessFee AccountOpen GradeCheck.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
Import FrameCode FrameFields FrameCall FrameContract.
Implicit Types (b k n:N).
Import Grade.
Implicit Types (l:Level).
Import GradeRules GradeInvoke.
From Candidate Require Import FeeTable.
Import GradeTable.
Implicit Types (D:grades).
Import GradeTable DispatchMap.
From Candidate Require Import RollOption.
From Candidate.Round Require Import LayerBound.
Implicit Types (Q:World->list Pair->Prop).
Import FrameChain Grade GradeTable.
Import LongGrade.
Import FrameStore FrameFields WordData.
Implicit Types (a:word 64) (i j:N) (fs:list Pair).
Import BorrowTemp MarkBack.
Implicit Types (e expr arg:exp 64).
Import LoadTemp.
Import PushData GradeTable Grade.
Implicit Types (lo hi:N).
Import OpcodeRange.
Import OpcodeTree.
Import Grade GradeTable DispatchMap FrameContract.
Import FrameFields WordData.
Implicit Types (base:word 64) (width len:N).
Import KeySpace.


Implicit Types (f g:Pair) (vs:list (panSem.v 64)).
Import FrameFields FrameStore Grade AccessFee.
Definition tail (fn:decl 64):=match routine fn with
 | DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ q)))=>q
 | _=>Skip end.
Definition pass (fn:decl 64):=GradeCheck.walk (GradeTable.lookup AccountOpen.book) Charged (tail fn) Charged.
Lemma known:(pass guestFn_op_balance,pass guestFn_op_extcodehash,pass guestFn_op_extcodesize)=
 (Some Closed,Some Closed,Some Closed).
Proof. vm_compute;reflexivity. Qed.
Definition rules Q:=StackMap.stack_guard Q /\ MaskEffect.rule Q /\ AccountOpen.rules Q.
Lemma prefix Q (bonus:bool) akey bkey ash e p:rules Q->
 GradeCheck.walk (GradeTable.lookup AccountOpen.book) Charged p Charged=Some Closed->
 ensures (with_guard Q) Charged
 (DecCall akey ash (strlit "stack_pop") []
  (DecCall bkey One Store256.masked [ref akey]
    (DecCall AccessFee.cost One amount [e] (Seq (issue GradeTable.charge [expression bonus]) p)))) Open Closed.
Proof.
 intros (M&A&B) K. pose proof (CoreWrites.checks _ (proj1 (proj2 M))) as C.
 apply (GradeInvoke.binding _ _ _ _ _ _ _ Open Open Open Closed);
 [intros s vs _;apply BasicGas.pop;exact (proj1 M)|reflexivity|].
 apply (GradeInvoke.binding _ _ _ _ _ _ _ Open Open Open Closed);
 [intros s vs _;exact (MaskEffect.checked _ A vs)|reflexivity|].
 apply paid;[exact C|].
 exact (GradeCheck.correct _ _ _ (GradeTable.ok _ _ C (AccountOpen.shared _ M B)) _ _ _ K).
Qed.

Definition handlers:=[(strlit "op_balance",Charged);(strlit "op_extcodehash",Charged);
 (strlit "op_extcodesize",Charged);(AccountOpen.self,Charged)].
Lemma components (l1 l2 l3:option Level):
 (l1,l2,l3)=(Some Closed,Some Closed,Some Closed)->l1=Some Closed /\ l2=Some Closed /\ l3=Some Closed.
Proof. intros E;injection E as -> -> ->;auto. Qed.
Local Opaque AccountOpen.book GradeCheck.walk.
Theorem verified Q:rules Q->GradeTable.correct (with_guard Q) handlers.
Proof.
 intros M. destruct (components _ _ _ known) as (B&C&D). unfold pass in B,C,D.
 constructor.
 - apply (GradeRules.sound _ _ _ _ code_op_balance). exact (prefix _ false (strlit "av") (strlit "addr") ExpChecked.shape4 (ref (strlit "addr")) (tail guestFn_op_balance) M B).
 - constructor.
   + apply (GradeRules.sound _ _ _ _ code_op_extcodehash). exact (prefix _ false (strlit "av") (strlit "addr") ExpChecked.shape4 (ref (strlit "addr")) (tail guestFn_op_extcodehash) M C).
   + constructor.
     * apply (GradeRules.sound _ _ _ _ code_op_extcodesize). exact (prefix _ true (strlit "av") (strlit "addr") ExpChecked.shape4 (ref (strlit "addr")) (tail guestFn_op_extcodesize) M D).
     * constructor;[|constructor]. assert (X:AccountOpen.book AccountOpen.self=Some Charged) by exact (f_equal snd AccountOpen.entries).
       exact (AccountOpen.shared _ (proj1 M) (proj2 (proj2 M)) _ _ X).
Qed.
