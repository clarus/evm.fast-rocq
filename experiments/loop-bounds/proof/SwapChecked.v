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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances LastDigit ScratchArena BlockCode NormalBits.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushChecked JumpSlot JumpCheck ExpChecked SwapCode SwapWrite SwapRule SwapLimit DecodeByte BitCount SwapNext SwapMax SwapDigits SwapSelect.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).
Import FrameCongruence.
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall Grade GradeTable.
Implicit Types (l:Level) (k n:N).
Import ChargeGas.
Implicit Types (Q:World->list Pair->Prop).
Import CoreWrites.
Import FrameLocal.
From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields FrameChain FrameLocal WordData.
Implicit Types (i j:N).
Import Trap.
Import PushCode.

Import PushWorld.
Implicit Types (len:N).
Import SwapCode.
Implicit Types (e arg lhs rhs:exp 64).
Import SwapRule.
Import SwapLimit.
Import DecodeByte.
Import SwapNext.
Import SwapMax.
Import SwapDigits.

Definition check := Op And [Cmp NotEqual (lit 0) (Cmp Lower (lit 81) (ref imm));
 Cmp NotEqual (lit 0) (Cmp Lower (ref imm) (lit 128))].
Definition tail := Seq (If check (Raise exception (lit 10)) Skip) program.
Definition code := Seq (issue charge [lit 3]) (DecCall imm One code_imm [] tail).
Definition exchange := strlit "op_exchange".
Lemma lookup : FLOOKUP installed exchange=Witness.binding guestFn_op_exchange.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_op_exchange)). Qed.
Lemma narrow Q : rules Q ->condition (with_guard Q) tail imm.
Proof.
 intros M s k r t i P I A X E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)];
 destruct (FrameFields.fork _ _ _ _ _ _ Y) as (w&_&U);destruct (negb _).
 - exact (GradeRules.throw _ Charged _ _ _ _ _ _ _ P I U).
 - contradiction (W (proj1 (LoopCases.skip _ _ _ U))).
 - destruct (GradeRules.raised _ _ _ _ _ U) as (v&T&_);discriminate.
 - destruct (LoopCases.skip _ _ _ U) as [_ ->].
   destruct (SwapSelect.setup _ _ _ _ A X F) as (u&B&D&H&h&G&R).
   rewrite R. rewrite <-H in P;rewrite <-D in I. exact (SwapMax.final Q u _ _ h M P I B G).
Qed.
Local Opaque ExpChecked.common.
Theorem checked Q : rules Q ->sound (with_guard Q) ExpChecked.common->
 specification (with_guard Q) exchange Charged.
Proof.
 intros M C. apply (GradeRules.sound _ _ _ _ lookup).
 change (ensures (with_guard Q) Charged code Open Closed).
 apply fee;[exact (proj2 (proj2 (proj2 M)))|].
 apply SwapNext.narrow;[exact (C _ _ (proj1 (JumpCheck.two _ _ DecodeByte.data)))|exact immediate|exact (narrow _ M)].
Qed.
