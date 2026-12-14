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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact LoadTemp PushData OpcodeRange OpcodeTree LoadMap MemoryRule MemoryWrite IssueCharge StoreOpcode EndFrame EndOpcode CopyOpcode MemoryMap Store256 StoreBytes SafeCall PaintEffect PaintCode PaintLoop PaintWord LowerWrite .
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

Definition lease Q key len:=forall m f fs,chain m f fs->Q m (f::fs)->ready m->
 exists base,ptr m key base /\ Buffer.area base len /\ PushCode.excludes (f::fs) base len /\
 (forall m1,FrameFields.reg m1=FrameFields.reg m->Buffer.limited base len (mem m) (mem m1)->Q m1 (f::fs)).
Lemma use_lease Q key len s k t:lease Q key len->
 (forall a,ptr (image s) key a->Buffer.area a len->PaintCode.delta a len s t)->
 has_level (with_guard Q) Charged k (image s)->has_level (with_guard Q) Charged k (image t).
Proof.
 intros M A (n&(f&fs&C&I&->)&L&R).
 destruct (M _ _ _ C I R) as (base&X&Y&D&U).
 destruct (A _ X Y) as [G [_ H]].
 assert (Z:FrameFields.reg (image t)=FrameFields.reg (image s)) by exact G.
 destruct (PushWorld.guarded (image s) (image t) _ _ C R
  ltac:(unfold PushWorld.same_key,ptr;rewrite Z;auto) (PushWorld.protect (image s) (image t) _ _ _ D H)) as (C1&R1&T).
 exists (total (image t) (f::fs)). split;[|split;[lia|assumption]].
 exists f,fs;split;[exact C1|split;[exact (U _ Z H)|reflexivity]].
Qed.
Definition buf :=strlit "sk_buf".
Definition work :=strlit "evm_key_buf".
Definition mk :=strlit "sk_make".
Definition get :=strlit "get_transient_storage".
Definition tload :=strlit "op_tload".
Lemma code_op_tload : FLOOKUP installed (strlit "op_tload")=Witness.binding guestFn_op_tload.
Proof. exact (eq_refl (Witness.binding guestFn_op_tload) <: FLOOKUP installed (strlit "op_tload")=Witness.binding guestFn_op_tload). Qed.
Lemma code_sk_make : FLOOKUP installed (strlit "sk_make")=Witness.binding guestFn_sk_make.
Proof. exact (eq_refl (Witness.binding guestFn_sk_make) <: FLOOKUP installed (strlit "sk_make")=Witness.binding guestFn_sk_make). Qed.
Lemma chunk base width a len s v val t:PaintLoop.in_bounds base width a len->
 from s (strlit "memcpy") [V a;val;V (W len)] (Some (panSem.Return v)) t->PaintCode.delta base width s t.
Proof.
 intros H (p&l&ret0&L&E&T). unfold lookup_code in L;rewrite PolyCode.code_memcpy in L.
 cbn [Witness.binding guestFn_memcpy] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as P I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (proj2 (PaintEffect.effect base width true a len u _ _ H eq_refl eq_refl E)) end.
Qed.
Lemma line_copy base width a len s e expr t:proper s->gives s e a->PaintLoop.in_bounds base width a len->
 run (issue (strlit "memcpy") [e;expr;lit len]) s None t->PaintCode.delta base width s t.
Proof.
 intros C X Y E. destruct (FrameCall.regular _ _ _ _ C E) as (vs&u&R&(x0&F)&->).
 cbn [OPT_MMAP] in R;unfold gives in X;rewrite X in R.
 destruct (eval s expr) as [z|];[|discriminate R];injection R as <-.
 exact (chunk base width a len s x0 z u Y F).
Qed.
