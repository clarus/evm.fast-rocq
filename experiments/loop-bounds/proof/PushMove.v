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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld.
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

Lemma save s f a j r t : ptr (image s) ev (exec f)->has ns a s->has ncap (W j) s->
 run save_stack s r t->r=None /\ image t=update (image s) f a j /\ locals t=locals s.
Proof.
 intros P A B E. destruct (FrameStore.saved _ _ _ _ _ _ _ _ _ P (var _ _ _ A) E) as (u&Y&L&F).
 assert (K:ptr (image u) ev (exec f)) by (rewrite Y;exact P).
 assert (H:has ncap (W j) u) by (unfold has;rewrite L;exact B).
 destruct (FrameStore.stored _ _ _ _ _ _ _ _ K (var _ _ _ H) F) as [-> [T M]].
 rewrite T,Y,M,L;split;[reflexivity|split;reflexivity].
Qed.
Definition copy := issue (strlit "memcpy") [ref ns;field ev 8;times sp 32].
Lemma copied s r t a i : proper s->has ns a s->has sp (W i) s->PaintLoop.set_up a (i*32)->
 run copy s r t ->r=None /\ PaintCode.delta a (i*32) s t /\ locals t=locals s.
Proof.
 intros C A S R E.
 destruct (Unpack.direct (Some None) _ _ _ _ _ C E) as
 (h&z&(vs&F&G)&Y).
 pose proof (var _ _ _ A) as D. pose proof (LastDigit.mul _ _ _ 32 (var _ _ _ S)) as K.
 cbn [OPT_MMAP] in F. unfold gives in D,K. unfold times in F. rewrite D,K in F.
 destruct (eval s (field ev 8)) as [v|] eqn:U;[|discriminate F].
 destruct (FrameStore.atom_load s _ v U) as [w ->].
 injection F as X;subst vs.
 destruct (PaintEffect.copy _ _ _ _ _ _ R G) as [-> B].
 destruct Y as [(v&_&[-> ->])|(H&_)];[|contradiction].
 split;[reflexivity|split;[exact B|reflexivity]].
Qed.
Lemma moved s f a i j r t :
 proper s->ptr (image s) ev (exec f)->has ns a s->has sp (W i) s->has ncap (W j) s->
 PaintLoop.set_up a (i*32)->run move_stack s r t->
 r=None /\ locals t=locals s /\
 (exists (m:World),FrameFields.reg m=FrameFields.reg (image s) /\
   Buffer.limited a (i*32) (mem (image s)) (mem m) /\ image t=update m f a j).
Proof.
 intros C P A S N0 R E. destruct (LoopCases.seq _ _ _ _ _ (fun z u D=>proj1 (copied _ _ _ _ _ C A S R D)) E)
 as (u&B&D). destruct (copied _ _ _ _ _ C A S R B) as [_ [[G [_ Y]] L]].
 assert (K:ptr (image u) ev (exec f)) by (unfold FrameFields.ptr;cbn [image FrameFields.reg];rewrite G;exact P).
 assert (H:has ncap (W j) u) by (unfold has;rewrite L;exact N0).
 assert (F:has ns a u) by (unfold has;rewrite L;exact A).
 destruct (save _ _ _ _ _ _ K F H D) as [-> [M T]]. split;[reflexivity|].
 split;[congruence|exists (image u);split;[exact G|split;assumption]].
Qed.
