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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushChecked JumpSlot JumpCheck ExpChecked SwapCode SwapWrite SwapRule SwapLimit DecodeByte BitCount.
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

Definition condition J p key := forall s k r t i,
 proper s->has_level J Charged k (image s)->i<256->has key (W i) s->
 run p s r t->post J Charged Closed k r (image t).
Lemma narrow J name args key p : specification J name Open->
 (forall s vs v t,from s name vs (Some (panSem.Return v)) t->small v)->
 condition J p key->ensures J Charged (DecCall key One name args p) Charged Closed.
Proof.
 intros M A B s k r t P I E.
 destruct (Unpack.binding_run _ _ _ _ _ _ _ _ P E) as (u&z&(vs&V0&F)&H).
 pose proof (Grade.call J Charged Open Charged _ _ _ _ _ _ (M _ ) eq_refl P I F) as N.
 destruct H as [(v&h&->&_&K&->)|(Z&->&->)].
 - destruct (A _ _ _ _ F) as (i&Y&->).
   exact (B (Meter.later s key (V (W i)) u) k _ _ i (from_end _ _ _ _ _ P F) N Y (WordData.local _ _ _) K).
 - destruct z as [[]|];try contradiction;exact N.
Qed.
Local Opaque ExpChecked.common.
Theorem checked Q : rules Q ->sound (with_guard Q) ExpChecked.common->
 specification (with_guard Q) swn Charged.
Proof.
 intros [A [B [C D]]] M. apply (GradeRules.sound _ _ _ _ next_code).
 change (ensures (with_guard Q) Charged SwapLimit.next Open Closed). apply fee;[exact D|].
 destruct (JumpCheck.two _ _ DecodeByte.data) as [U V0].
 eapply (GradeInvoke.binding _ _ _ _ _ _ _ Charged Open Charged Closed);
 [intros s vs _;apply (M _ _ U)|reflexivity|].
 apply narrow;[exact (M _ _ V0)|exact decoded|].
 intros s k r t i P I K H E.
 assert (T:i+1<2^64) by (clear - K;lia).
 assert (Y:sufficient s (SwapLimit.limit a_name) (lit 0) (ref a_name)).
 { apply (SwapLimit.successor s a_name i _ _ 0 i H T (lit_ok s 0) (var _ _ _ H));clear;lia. }
 exact (SwapRule.check Q s _ _ _ 2 k _ _ B C (pc_ok _ 2 (BasicGas.counter _ A)) P I Y E).
Qed.
