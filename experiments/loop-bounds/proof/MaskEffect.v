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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact LoadTemp PushData OpcodeRange OpcodeTree LoadMap MemoryRule MemoryWrite IssueCharge StoreOpcode EndFrame EndOpcode CopyOpcode MemoryMap Store256 StoreBytes SafeCall PaintEffect PaintCode PaintLoop PaintWord LowerWrite KeySpace Transient StorageMap OnlyEvm ReadOnly CellVars WorldFlow DigitsScope ScalarGlobal .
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

Import FrameStore FrameFields.
Definition field m m1 f:=FrameFields.reg m1=FrameFields.reg m /\
 Buffer.limited (plus (exec f) 240) 24 (mem m) (mem m1).
Definition rule Q:=forall m f fs,chain m f fs->Q m (f::fs)->ready m->
 Buffer.area (exec f) 280 /\ (forall m1,field m m1 f->Q m1 (f::fs)).
Lemma bounds f:Buffer.area (exec f) 280->Buffer.area (plus (exec f) 240) 24.
Proof.
 intros A. unfold Buffer.area;rewrite (Buffer.offset _ _ 240 A ltac:(lia)).
 unfold Buffer.area in A;split;lia.
Qed.
Lemma range f w:Buffer.area (exec f) 280->Buffer.within (plus (exec f) 240) 24 w->
 exists j,240<=j<264 /\ w=plus (exec f) j.
Proof.
 intros A B. unfold Buffer.within in B. rewrite (Buffer.offset _ _ 240 A ltac:(lia)) in B.
 exists (w2n w-w2n (exec f));split;[lia|apply word_eq_w2n;rewrite (Buffer.offset _ _ (w2n w-w2n (exec f)) A ltac:(lia));lia].
Qed.
Lemma inside m m1 f:Buffer.area (exec f) 280->field m m1 f->FrameCongruence.inside m m1 f.
Proof.
 intros A [G L]. split;[exact G|]. intros w H. apply L;intro B. destruct (range _ _ A B) as (j&K&T).
 apply H;left;exists j;split;[lia|exact T].
Qed.
Lemma cc m m1 f j:FrameChain.separate f->Buffer.area (exec f) 280->field m m1 f->j<104->
 read m1 (cont f) j=read m (cont f) j.
Proof.
 intros D A [_ L] J. unfold read;f_equal;apply L;intro B.
 destruct (range _ _ A B) as (k&K&T). apply (D k j ltac:(lia) J);symmetry;exact T.
Qed.
Lemma ev_at m m1 f j:Buffer.area (exec f) 280->field m m1 f->j<240->
 read m1 (exec f) j=read m (exec f) j.
Proof.
 intros A [_ L] J. unfold read;f_equal;apply L. unfold Buffer.within.
 rewrite (Buffer.offset _ _ j A ltac:(lia)),(Buffer.offset _ _ 240 A ltac:(lia));lia.
Qed.
Lemma holds m m1 f fs:chain m f fs->ready m->Buffer.area (exec f) 280->field m m1 f->
 chain m1 f fs /\ ready m1 /\ total m1 (f::fs)=total m (f::fs).
Proof.
 intros C R A M. pose proof (proj1 (proj2 C)) as D0.
 assert (D:FrameChain.separate f) by (inversion D0;assumption).
 assert (K:FrameCongruence.governed m m1 f).
 { split;[exact (inside _ _ _ A M)|]. unfold FrameCongruence.same_links;repeat split;apply cc;try assumption;lia. }
 destruct (FrameCongruence.preserve _ _ _ _ K C) as [C1 U].
 assert (R1:ready m1).
 { apply (proj2 (FrameChain.on _ _ (proj1 C1))). unfold FrameChain.awake.
   rewrite (cc _ _ _ 32 D A M),(ev_at _ _ _ 104 A M) by lia. exact (proj1 (FrameChain.on _ _ (proj1 C)) R). }
 split;[exact C1|]. split;[exact R1|]. cbn [total];rewrite U. unfold weight,gas.
 rewrite (ev_at _ _ _ 64 A M),(ev_at _ _ _ 192 A M) by lia.
 rewrite <- (activity _ _ (proj1 C)), <- (activity _ _ (proj1 C1)).
 rewrite (FrameFields.awake _ R),(FrameFields.awake _ R1);reflexivity.
Qed.
Lemma safe:NoEvmErr.safe Store256.masked.
Proof. apply OnlyEvm.pool;vm_cast_no_check (eq_refl true). Qed.
Theorem checked Q:rule Q->specification (with_guard Q) Store256.masked Open.
Proof.
 intros H vs s n r t P (f&fs&C&I&->) R F. pose proof F as (_&_&_&_&_&K).
 destruct r as [[| | | |v|id v|u]|];try contradiction;[|intros ->;exfalso;exact (safe _ _ _ _ P F)|exact Logic.I].
 destruct (H _ _ _ C I R) as [A B].
 destruct (Store256.mask _ _ _ _ _ P (proj1 (proj1 C)) (bounds _ A) F) as [G [_ L]].
 assert (Y:field (image s) (image t) f) by (split;[exact G|exact L]).
 destruct (holds _ _ _ _ C R A Y) as [C1 [R1 T]].
 exists (total (image t) (f::fs)). split;[|split;[lia|assumption]].
 exists f,fs;split;[exact C1|split;[exact (B _ Y)|reflexivity]].
Qed.
