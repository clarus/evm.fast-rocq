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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact LoadTemp PushData OpcodeRange .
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

Definition header p:=match p with Seq (If _ q _) _=>q|_=>Skip end.
Definition rest p:=match p with Seq _ q=>q|_=>Skip end.
Definition body0 :=routine guestFn_op_dispatch.
Definition front:=header body0.
Definition middle:=header (rest body0).
Definition dynamic:=header (rest (rest body0)).
Definition last:=rest (rest (rest (rest body0))).
Definition log:=strlit "op_log".
Definition covered D:=
 (GradeCheck.walk (ordinary D) Terminal front Open,
  GradeCheck.walk (ordinary D) Terminal middle Open,
  GradeCheck.walk (ordinary D) Terminal (rest dynamic) Open,
  GradeCheck.walk (ordinary D) Terminal last Open).
Definition fits D:=covered D=(Some Closed,Some Closed,Some Closed,Some Closed).
Lemma within J D:GradeCheck.valid J (ordinary D)->fits D->
 PushData.proved J->bounded J log 4 Terminal->section J 0 (2^64) body0.
Proof.
 intros M A X Z. unfold fits,covered in A;injection A as B C H K.
 apply (split_at _ _ _ 32);[lia|lia|exact (direct J _ _ front D M B)|].
 apply (split_at _ _ _ 96);[lia|lia|exact (direct J _ _ middle D M C)|].
 apply (split_at _ _ _ 160);[lia|lia| |].
 - apply (split_at _ _ _ 128);[lia|lia| |exact (direct J _ _ (rest dynamic) D M H)].
   apply (OpcodeRange.call _ _ _ push 95 32 Charged X);[reflexivity|lia|lia|lia].
 - apply (split_at _ _ _ 165);[lia|lia| |exact (direct J _ _ last D M K)].
   apply (OpcodeRange.call _ _ _ log 160 4 Terminal Z);[reflexivity|lia|lia|lia].
Qed.
Lemma code_op_dispatch : FLOOKUP installed (strlit "op_dispatch")=Witness.binding guestFn_op_dispatch.
Proof. exact (eq_refl (Witness.binding guestFn_op_dispatch) <: FLOOKUP installed (strlit "op_dispatch")=Witness.binding guestFn_op_dispatch). Qed.
Theorem specification_ok J :section J 0 (2^64) body0->Grade.specification J FrameCode.op Terminal.
Proof.
 intros M vs s n r t P I R (p&loc&ret&A&F&_). unfold lookup_code,FrameCode.op in A;rewrite code_op_dispatch in A.
 cbn [Witness.binding guestFn_op_dispatch] in A.
 destruct (_ && _)%bool eqn:B in A;[|discriminate A].
 apply Bool.andb_true_iff in B as [_ V0];apply bool_decide_spec in V0. cbn [params] in V0.
 destruct vs as [|[[w]| |] [|v vs]];repeat match goal with
 | L:list.LIST_REL _ (_::_) _ |- _ => inversion L;clear L;subst end;
 try solve [discriminate|inversion V0|match goal with H:list.LIST_REL _ [] (_::_) |- _=>inversion H end].
 injection A as V1 U Z;subst p loc ret.
 match type of F with run _ ?s0 _ _=>set (m0:=s0) in * end.
 refine (M m0 (w2n w) n r t P _ _ _ F).
 - rewrite id_n;reflexivity.
 - pose proof (word_span w);lia.
 - exists n;split;[exact I|split;[reflexivity|exact R]].
Qed.
Theorem action_ok J D:checks J->GradeTable.sound J D->fits D->
 PushData.proved J->bounded J log 4 Terminal->FrameContract.action J FrameCode.op FrameFields.ready.
Proof.
 intros M H B X Z. exact (Grade.function _ _ _ (specification_ok _ (within _ _ (known _ _ M H X) B X Z)) (or_introl eq_refl)).
Qed.
