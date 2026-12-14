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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances LastDigit ScratchArena BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushChecked JumpSlot JumpCheck ExpChecked.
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

Definition pos1 := strlit "i".
Definition pos2 := strlit "j".
Definition stk := strlit "stk".
Definition pa := strlit "pa".
Definition pb := strlit "pb".
Definition val1 := strlit "a".
Definition val2 := strlit "b".
Definition addr key := Op Add [ref stk;Panop Mul [Op Sub [Op Sub [ref sp;lit 1];ref key];lit 32]].
Definition index a len i := plus a ((len-1-i)*32).
Definition writes := Seq (Store (ref pa) (ref val2))
 (Seq (Store (ref pb) (ref val1)) (panLang.Return (lit 0))).
Definition loads := Dec val1 Quartet.four (panLang.Load Quartet.four (ref pa))
 (Dec val2 Quartet.four (panLang.Load Quartet.four (ref pb)) writes).
Definition code := Dec sp One (field ev 16) (Dec stk One (field ev 8)
 (Dec pa One (addr pos1) (Dec pb One (addr pos2) loads))).
Definition swap := strlit "stack_swap_positions".
Lemma eq : routine guestFn_stack_swap_positions=code.
Proof. reflexivity. Qed.
Lemma lookup : FLOOKUP installed swap=Witness.binding guestFn_stack_swap_positions.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_stack_swap_positions)). Qed.
Definition footprint a n s r t := r=Some (panSem.Return (V (W 0))) /\
 globals t=globals s /\ Buffer.limited a (n*32) (memory s) (memory t).
Lemma one s r t e name a i n v :
 Buffer.area a (n*32)->i<n ->gives s e (plus a (i*32))->eval s name=Some v->shape_of v=Quartet.four->
 run (Store e name) s r t->r=None /\ globals t=globals s /\ locals t=locals s /\
 Buffer.limited a (n*32) (memory s) (memory t).
Proof.
 intros A B H D S E. destruct (Quartet.quad _ S) as (x&y&c&d&->).
 destruct (StoreFour.wrote _ _ _ _ _ _ _ _ _ _ H D E) as [-> [-> _]].
 split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
 pose proof (Buffer.offset _ _ (i*32) A ltac:(lia)) as K.
 eapply (Buffer.enlarge (plus a (i*32)) 32);[lia|lia|].
 apply StoreFour.footprint. unfold Buffer.area in *. lia.
Qed.
Lemma store_both a n i j s r t v1 v2 :
 Buffer.area a (n*32)->i<n ->j<n->has pa (plus a (i*32)) s->has pb (plus a (j*32)) s->
 eval s (ref val1)=Some v1 ->shape_of v1=Quartet.four->
 eval s (ref val2)=Some v2 ->shape_of v2=Quartet.four->
 run writes s r t ->footprint a n s r t.
Proof.
 intros A B C P Q0 X D Y F E.
 destruct (LoopCases.seq _ _ _ _ _ (fun z u H=>proj1 (one _ _ _ _ _ _ _ _ _ A B (var _ _ _ P) Y F H)) E) as (u&U&J).
 destruct (one _ _ _ _ _ _ _ _ _ A B (var _ _ _ P) Y F U) as [_ [G [L M]]].
 assert (R:has pb (plus a (j*32)) u) by (unfold has;rewrite L;exact Q0).
 assert (K:eval u (ref val1)=Some v1) by (cbn [eval ref];rewrite L;exact X).
 destruct (LoopCases.seq _ _ _ _ _ (fun z h H=>proj1 (one _ _ _ _ _ _ _ _ _ A C (var _ _ _ R) K D H)) J) as (h&T&I).
 destruct (one _ _ _ _ _ _ _ _ _ A C (var _ _ _ R) K D T) as [_ [G1 [_ M1]]].
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok h 0) I) as [-> ->].
 split;[reflexivity|split;[exact (eq_trans G1 G)|exact (Buffer.join _ _ _ _ _ M M1)]].
Qed.
Lemma exchange a n i j s r t :
 Buffer.area a (n*32)->i<n->j<n->has pa (plus a (i*32)) s->has pb (plus a (j*32)) s->
 run loads s r t ->footprint a n s r t.
Proof.
 intros A B C P Q0 E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v1&u&_&D&F&->).
 destruct (Unpack.scope _ _ _ _ _ _ _ F) as (v2&h&_&G&H&->).
 set (s0:=set_var val2 v2 (set_var val1 v1 s)) in *.
 assert (X:eval s0 (ref val1)=Some v1).
 { unfold s0;cbn [eval ref set_var set_locals locals]. rewrite !FLOOKUP_UPDATE.
   repeat destruct (decide _);try discriminate;congruence. }
 assert (Y:eval s0 (ref val2)=Some v2).
 { unfold s0;cbn [eval ref set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence. }
 assert (P0:has pa (plus a (i*32)) s0) by (apply FrameFields.other;[discriminate|apply FrameFields.other;[discriminate|exact P]]).
 assert (Q1:has pb (plus a (j*32)) s0) by (apply FrameFields.other;[discriminate|apply FrameFields.other;[discriminate|exact Q0]]).
 exact (store_both _ _ _ _ _ _ _ _ _ A B C P0 Q1 X D Y G H).
Qed.
