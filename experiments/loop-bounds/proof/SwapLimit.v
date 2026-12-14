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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushChecked JumpSlot JumpCheck ExpChecked SwapCode SwapWrite SwapRule.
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

Definition item := strlit "item".
Definition a_name := strlit "n".
Definition b_name := strlit "m".
Definition mx := strlit "mx".
Definition imm := strlit "imm".
Definition code_imm := strlit "code_imm".
Definition decode := strlit "decode_single".
Definition maximum := strlit "max".
Definition limit key := Cmp Lower (field ev 16) (Op Add [ref key;lit 1]).
Definition ordinary := Cmp NotLower (ref item) (field ev 16).
Definition single := Seq (issue charge [lit 3]) (branch ordinary (lit 0) (ref item) 1).
Definition next := Seq (issue charge [lit 3]) (DecCall imm One code_imm []
 (DecCall a_name One decode [ref imm] (branch (limit a_name) (lit 0) (ref a_name) 2))).
Definition sw := strlit "op_swap".
Definition swn := strlit "op_swapn".
Lemma single_code : FLOOKUP installed sw=Witness.binding guestFn_op_swap.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_op_swap)). Qed.
Lemma next_code : FLOOKUP installed swn=Witness.binding guestFn_op_swapn.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_op_swapn)). Qed.
Lemma below s f fs len n a :
 ptr (image s) ev (exec f)->layout (image s) f fs len n->gives s (field ev 16) a->a=W len.
Proof.
 intros P A X. pose proof (FrameStore.scalar s _ _ (exec f) _ P X) as L.
 rewrite (proj1 (proj2 (proj2 A))) in L;injection L as ->;reflexivity.
Qed.
Lemma plain s : sufficient s ordinary (lit 0) (ref item).
Proof.
 intros f fs len n P A t E.
 destruct (FrameFields.compared _ _ _ _ _ _ _ _ E) as (w&a&W0&K&D).
 rewrite (below _ _ _ _ _ _ P A K) in D.
 pose proof (proj1 A). pose proof (proj1 (proj2 A)).
 cbn [word_cmp] in D. rewrite word_lo_w2n,natural in D by lia.
 destruct (w2n w<?len) eqn:B.
 - apply N.ltb_lt in B. destruct (LoopCases.skip _ _ _ D) as [_ ->].
   split;[reflexivity|exists 0,(w2n w);split;[lia|split;[lia|split;[reflexivity|apply as_n,W0]]]].
 - destruct (GradeRules.raised _ _ _ _ _ D) as (val&Y&_);discriminate.
Qed.
Lemma successor s key k lhs rhs i j : has key (W k) s->k+1<2^64->
 gives s lhs (W i)->gives s rhs (W j)->i<=k->j<=k->sufficient s (limit key) lhs rhs.
Proof.
 intros X H U V0 L M f fs len n P A t E.
 destruct (FrameFields.compared _ _ _ _ _ _ _ _ E) as (a&w&K&W0&D).
 rewrite (below _ _ _ _ _ _ P A K) in D.
 pose proof (add_n _ _ _ _ _ (var _ _ _ X) (lit_ok s 1)) as Y.
 unfold gives in Y,W0;rewrite Y in W0;injection W0 as <-.
 pose proof (proj1 A). pose proof (proj1 (proj2 A)).
 cbn [word_cmp] in D. rewrite word_lo_w2n,!natural in D by lia.
 destruct (len<?k+1) eqn:B.
 - destruct (GradeRules.raised _ _ _ _ _ D) as (val&T&_);discriminate.
 - apply N.ltb_ge in B. destruct (LoopCases.skip _ _ _ D) as [_ ->].
   split;[reflexivity|exists i,j;split;[lia|split;[lia|auto]]].
Qed.
Definition rules Q := BasicGas.access Q /\ discipline Q /\ preserved Q /\ GradeTable.checks (with_guard Q).
Theorem checked Q : rules Q->specification (with_guard Q) sw Charged.
Proof.
 intros [A [B [C D]]]. apply (GradeRules.sound _ _ _ _ single_code).
 change (ensures (with_guard Q) Charged single Open Closed). apply fee;[exact D|].
 intros s k r t P I E. exact (SwapRule.check _ _ _ _ _ _ _ _ _ B C
    (pc_ok _ _ (BasicGas.counter _ A)) P I (plain s) E).
Qed.
