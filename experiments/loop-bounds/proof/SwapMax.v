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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushChecked JumpSlot JumpCheck ExpChecked SwapCode SwapWrite SwapRule SwapLimit DecodeByte BitCount SwapNext.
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

Lemma lookup : FLOOKUP installed maximum=Witness.binding guestFn_max.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_max)). Qed.
Definition line := Seq (If (Cmp Lower (ref val2) (ref val1)) (panLang.Return (ref val1)) Skip)
 (panLang.Return (ref val2)).
Lemma body s i j r t : i<256->j<256->has val1 (W i) s->has val2 (W j) s->
 run line s r t->r=Some (panSem.Return (V (W (N.max i j)))) /\ image t=image s.
Proof.
 intros A B I J E. pose proof (WordData.lower s _ _ j i (var _ _ _ J) (var _ _ _ I) ltac:(lia) ltac:(lia)) as K.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)];
 pose proof (Unpack.choice _ _ _ _ _ _ _ K Y) as H;destruct (j<?i) eqn:D.
 - apply N.ltb_lt in D;rewrite N.max_l by lia.
   destruct (LoopCases.ret _ _ _ _ _ (var _ _ _ I) H) as [-> ->];split;reflexivity.
 - contradiction (W (proj1 (LoopCases.skip _ _ _ H))).
 - destruct (LoopCases.ret _ _ _ _ _ (var _ _ _ I) H) as [X _];discriminate X.
 - apply N.ltb_ge in D;rewrite N.max_r by lia. destruct (LoopCases.skip _ _ _ H) as [_ ->].
   destruct (LoopCases.ret _ _ _ _ _ (var _ _ _ J) F) as [-> ->];split;reflexivity.
Qed.
Lemma spec s i j r t : i<256 -> j<256 ->from s maximum [V (W i);V (W j)] r t->
 r=Some (panSem.Return (V (W (N.max i j)))) /\ image t=image s.
Proof.
 intros I J (p&loc&ret&A&E&_). unfold lookup_code in A;rewrite lookup in A.
 cbn [Witness.binding guestFn_max] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as U V0 H. subst p loc ret.
 match type of E with run _ ?u _ _ =>exact (body u i j _ _ I J eq_refl eq_refl E) end.
Qed.
Definition finish := DecCall mx One maximum [ref a_name;ref b_name]
 (branch (SwapLimit.limit mx) (ref a_name) (ref b_name) 2).
Definition pair s := exists i j,i<256 /\ j<256 /\ has a_name (W i) s /\ has b_name (W j) s.
Lemma final Q s k r t : rules Q ->proper s->has_level (with_guard Q) Charged k (image s)->
 pair s->run finish s r t->post (with_guard Q) Charged Closed k r (image t).
Proof.
 intros [A [B [C D]]] P I (i&j&L&H&X&Y) E.
 destruct (Unpack.binding_run _ _ _ _ _ _ _ _ P E) as (u&z&(vs&F&G)&Z).
 cbn [OPT_MMAP eval ref] in F. unfold has in X,Y;rewrite X,Y in F;injection F as J;subst vs.
 destruct (spec _ _ _ _ _ L H G) as [-> M].
 destruct Z as [(v&h&F&_&T&->)|(K&_)];[|contradiction].
 injection F as F;subst v.
 set (s0:=Meter.later s mx (V (W (N.max i j))) u) in *.
 assert (U:has mx (W (N.max i j)) s0) by apply WordData.local.
 assert (V1:has a_name (W i) s0) by (unfold s0,Meter.later;apply FrameFields.other;[discriminate|exact X]).
 assert (V2:has b_name (W j) s0) by (unfold s0,Meter.later;apply FrameFields.other;[discriminate|exact Y]).
 assert (W0:sufficient s0 (SwapLimit.limit mx) (ref a_name) (ref b_name)).
 { apply (successor s0 mx (N.max i j) _ _ i j U);[lia|exact V1|exact V2|lia|lia]. }
 rewrite <-M in I.
 exact (SwapRule.check Q s0 _ _ _ 2 k _ _ B C (pc_ok _ 2 (BasicGas.counter _ A))
  (from_end _ _ _ _ _ P G) I W0 T).
Qed.
