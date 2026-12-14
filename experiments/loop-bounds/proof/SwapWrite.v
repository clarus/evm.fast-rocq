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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushChecked JumpSlot JumpCheck ExpChecked SwapCode.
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

Lemma address s a key len i :
 has key (W i) s->has sp (W len) s->has stk a s->i<len->len<=1024->
 gives s (addr key) (index a len i).
Proof.
 intros P S A H K. unfold addr,index,plus. apply WordData.add;[exact A|].
 apply LastDigit.mul. apply WordData.sub_n.
 - apply WordData.sub_n;[exact S|apply lit_ok|lia|lia].
 - exact P.
 - lia.
 - lia.
Qed.
Lemma positioned s a len i j n r t :
 Buffer.area a (n*32)->i<len->j<len->len<=n->n<=1024->
 has pos1 (W i) s->has pos2 (W j) s->has sp (W len) s->has stk a s->
 run (Dec pa One (addr pos1) (Dec pb One (addr pos2) loads)) s r t->footprint a n s r t.
Proof.
 intros A B C D H X Y S T E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (address _ _ _ _ _ X S T B ltac:(lia)) E) as (u&F&->).
 set (s0:=set_var pa (V (index a len i)) s) in *.
 assert (K:gives s0 (addr pos2) (index a len j)).
 { apply address;[apply FrameFields.other;[discriminate|exact Y]|apply FrameFields.other;[discriminate|exact S]|
    apply FrameFields.other;[discriminate|exact T]|lia|lia]. }
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ K F) as (h&G&->).
 set (s1:=set_var pb (V (index a len j)) s0) in *.
 assert (P:has pa (index a len i) s1) by (apply FrameFields.other;[discriminate|apply WordData.local]).
 assert (Q0:has pb (index a len j) s1) by apply WordData.local.
 exact (exchange a n (len-1-i) (len-1-j) s1 _ _ A ltac:(lia) ltac:(lia) P Q0 G).
Qed.
Lemma body s f fs i j len n r t : ptr (image s) ev (exec f)->layout (image s) f fs len n->
 has pos1 (W i) s->has pos2 (W j) s->i<len->j<len->
 run SwapCode.code s r t->footprint (stack (image s) f) n s r t.
Proof.
 intros P [B [[_ H] [R [_ [[A _] _]]]]] X Y D J E.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v0&u&V0&_&M&->).
 rewrite (FrameStore.scalar s _ _ (exec f) _ P V0),R in M.
 set (s0:=set_var sp (V (W len)) s) in *.
 destruct (Unpack.scope _ _ _ _ _ _ _ M) as (v1&h&V1&_&F&->).
 rewrite (FrameStore.scalar s0 _ _ (exec f) _ P V1) in F.
 set (s1:=set_var stk (V (stack (image s) f)) s0).
 assert (T:has stk (stack (image s) f) s1) by apply WordData.local.
 assert (S:has sp (W len) s1) by (apply FrameFields.other;[discriminate|apply WordData.local]).
 assert (X0:has pos1 (W i) s1) by (apply FrameFields.other;[discriminate|apply FrameFields.other;[discriminate|exact X]]).
 assert (Y0:has pos2 (W j) s1) by (apply FrameFields.other;[discriminate|apply FrameFields.other;[discriminate|exact Y]]).
 exact (positioned _ _ _ _ _ _ _ _ A D J B H X0 Y0 S T F).
Qed.
Theorem spec s f fs i j len n r t : ptr (image s) ev (exec f)->layout (image s) f fs len n->
 i<len->j<len->from s swap [V (W i);V (W j)] r t->footprint (stack (image s) f) n s r t.
Proof.
 intros P L B D (p&loc&ret&A&E&_).
 unfold lookup_code in A;rewrite SwapCode.lookup in A.
 cbn [Witness.binding guestFn_stack_swap_positions] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as U V0 J. subst p loc ret.
 match type of E with run _ ?u _ _ =>exact (body u f fs i j len n _ _ P L eq_refl eq_refl B D E) end.
Qed.
