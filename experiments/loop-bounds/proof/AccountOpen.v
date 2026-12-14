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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact LoadTemp PushData OpcodeRange OpcodeTree LoadMap MemoryRule MemoryWrite IssueCharge StoreOpcode EndFrame EndOpcode CopyOpcode MemoryMap Store256 StoreBytes SafeCall PaintEffect PaintCode PaintLoop PaintWord LowerWrite KeySpace Transient StorageMap OnlyEvm ReadOnly CellVars WorldFlow DigitsScope ScalarGlobal MaskEffect AccessFee.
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
Import FrameFields FrameStore Grade.
Implicit Types (name:funname).
Definition fixed m m1 := forall key,In key [FrameCode.ev;FrameCode.cc;FrameRefill.empty]->
 forall a,ptr m key a->ptr m1 key a.
Definition footprint Q name :=forall s vs t f fs,proper s->chain (image s) f fs->
 Q (image s) (f::fs)->ready (image s)->FrameCall.returns s name vs t->
 fixed (image s) (image t) /\ FrameCongruence.preserved (image s) (image t) (f::fs) /\ Q (image t) (f::fs).
Lemma unchanged m m1 f fs : chain m f fs->ready m->fixed m m1->
 FrameCongruence.preserved m m1 (f::fs)->PushWorld.kept_frame m m1 f fs.
Proof.
 intros C R K H. pose proof (proj1 C) as F. destruct C as [[E G] [D [L [x X]]]].
 assert (Y:current m1 f) by (split;apply K;[left;reflexivity|exact E|right;left;reflexivity|exact G]).
 split.
 - split;[exact Y|split;[exact D|]]. split.
   + exact (FrameCongruence.retain _ _ _ _ (FrameCongruence.link_eq _ _ _ _ H)
     (FrameCongruence.shrink _ _ _ _ H) L).
   + exists x;apply K;[right;right;left;reflexivity|exact X].
 - split;[|exact (FrameCongruence.saved _ _ _ H)].
   apply (proj2 (FrameChain.on _ _ Y));unfold FrameChain.awake.
   rewrite (FrameCongruence.ck _ _ _ _ 32 H),(FrameCongruence.ex _ _ _ _ 104 H) by lia.
   exact (proj1 (FrameChain.on _ _ F) R).
Qed.
Theorem grade Q name:NoEvmErr.safe name->footprint Q name->specification (with_guard Q) name Open.
Proof.
 intros S A vs s n r t P (f&fs&C&I&->) R F. pose proof F as (_&_&_&_&_&K).
 destruct r as [[| | | |v|id v|u]|];try contradiction;[|intros ->;exfalso;exact (S _ _ _ _ P F)|exact Logic.I].
 destruct (A s vs t f fs P C I R ltac:(exists v;exact F)) as (G&B&X).
 destruct (unchanged _ _ _ _ C R G B) as (C1&R1&T).
 exists (total (image t) (f::fs)). split;[|split;[lia|assumption]].
 exists f,fs;split;[exact C1|split;[exact X|reflexivity]].
Qed.
Definition deps:=[strlit "get_account_optional";strlit "acct_empty";strlit "get_code";strlit "warm_address"].
Definition rules Q:=List.Forall (footprint Q) deps.
Lemma safe:List.Forall NoEvmErr.safe deps.
Proof.
 unfold deps. repeat constructor;apply OnlyEvm.pool;vm_cast_no_check (eq_refl true).
Qed.
Definition local_rules:=List.map (fun name=>(name,Open)) deps.
Lemma verified Q:rules Q->GradeTable.correct (with_guard Q) local_rules.
Proof.
 intros M. pose proof safe as S. unfold local_rules. unfold rules in M. unfold GradeTable.correct. rewrite List.Forall_forall.
 intros [name l0] Y. apply List.in_map_iff in Y as (j&V0&Z);injection V0 as -> <-.
 apply grade;[apply (proj1 (List.Forall_forall _ _) S _ Z)|apply (proj1 (List.Forall_forall _ _) M _ Z)].
Qed.
Definition derived:= [strlit "get_account";strlit "warm_after_charge";strlit "ext_code_of";strlit "acct_is_empty";strlit "op_selfbalance"].
Definition book:=derive (install ExpChecked.common local_rules) derived.
Definition look:=strlit "get_account".
Definition warm:=strlit "warm_after_charge".
Definition code:=strlit "ext_code_of".
Definition probe:=strlit "acct_is_empty".
Definition self:=strlit "op_selfbalance".
Lemma entries:(book look,book warm,book code,book probe,book self)=
 (Some Open,Some Open,Some Open,Some Open,Some Charged).
Proof. vm_compute;reflexivity. Qed.
Lemma shared Q:StackMap.stack_guard Q->rules Q->GradeTable.sound (with_guard Q) book.
Proof.
 intros M A. apply GradeTable.inferred;[exact (CoreWrites.checks _ (proj1 (proj2 M)))|].
 exact (installation _ _ _ (LoadTemp.shared _ M) (verified _ A)).
Qed.
