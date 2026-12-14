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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushChecked JumpSlot JumpCheck ExpChecked SwapCode SwapWrite.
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

Definition preserved Q := forall m f fs len n,chain m f fs->Q m (f::fs)->ready m->
 layout m f fs len n->forall m1,FrameFields.reg m1=FrameFields.reg m->
 Buffer.limited (stack m f) (n*32) (mem m) (mem m1)->Q m1 (f::fs).
Definition legal s len lhs rhs := exists i j,i<len /\ j<len /\ gives s lhs (W i) /\ gives s rhs (W j).
Definition ending lhs rhs k := Seq (issue swap [lhs;rhs])
 (Seq (issue pc_add [lit k]) (panLang.Return (lit 0))).
Definition gate e := If e (Raise exception (lit 2)) Skip.
Definition branch e lhs rhs k := Seq (gate e) (ending lhs rhs k).
Definition pc J k := ensures J Charged (Seq (issue pc_add [lit k]) (panLang.Return (lit 0))) Charged Closed.
Lemma pc_ok J k : specification J pc_add Open ->pc J k.
Proof.
 intros A. eapply GradeRules.seq;[|apply (GradeRules.exit _ _ _ Charged);reflexivity].
 apply (GradeInvoke.direct _ _ _ _ (Some None) Charged Open Charged Charged);
 try reflexivity. intros s vs H. apply A.
Qed.
Lemma action Q f fs len n s lhs rhs k r t :
 preserved Q->chain (image s) f fs->Q (image s) (f::fs)->ready (image s)->
 layout (image s) f fs len n->legal s len lhs rhs->total (image s) (f::fs)<k->
 proper s->run (issue swap [lhs;rhs]) s r t->
 r=None /\ has_level (with_guard Q) Charged k (image t).
Proof.
 intros D C I R A (i&j&H&K&X&Y) B P E.
 destruct (Unpack.direct (Some None) _ _ _ _ _ P E) as (u&z&(vs&F&G)&T).
 cbn [OPT_MMAP] in F;unfold gives in X,Y;rewrite X,Y in F;injection F as J;subst vs.
 destruct (SwapWrite.spec _ _ _ _ _ _ _ _ _ (proj1 (proj1 C)) A H K G) as [-> [L W0]].
 destruct T as [(v&_&[-> ->])|(Z&_)];[|contradiction].
 assert (M:FrameFields.reg (image u)=FrameFields.reg (image s)) by exact L.
 assert (U:kept_frame (image s) (image u) f fs).
 { apply PushWorld.guarded;[exact C|exact R| |].
   - unfold same_key,FrameFields.ptr;rewrite M;auto.
   - apply (protect _ _ (stack (image s) f) (n*32));[exact (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 A))))))|exact W0]. }
 destruct U as [Y0 [R1 J]]. split;[reflexivity|exists (total (image u) (f::fs));split].
 - exists f,fs;split;[exact Y0|split;[exact (D _ _ _ _ _ C I R A _ M W0)|reflexivity]].
 - split;[lia|exact R1].
Qed.
Definition sufficient s e lhs rhs :=
 forall f fs len n,ptr (image s) ev (exec f)->layout (image s) f fs len n->
 forall t,run (gate e) s None t->t=s /\ legal s len lhs rhs.
Lemma check Q s e lhs rhs j k r t :
 discipline Q->preserved Q->pc (with_guard Q) j->proper s->
 has_level (with_guard Q) Charged k (image s)->sufficient s e lhs rhs->
 run (branch e lhs rhs j) s r t ->post (with_guard Q) Charged Closed k r (image t).
Proof.
 intros O D K P I B E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)].
 - destruct (FrameFields.fork _ _ _ _ _ _ Y) as (v&_&G);destruct (negb _).
   + exact (GradeRules.throw _ Charged _ _ _ _ _ _ _ P I G).
   + contradiction (W (proj1 (LoopCases.skip _ _ _ G))).
 - destruct I as (cost0&(f&fs&C&T&->)&L&R).
   destruct (O _ _ _ C T R) as (len&n&A&_).
   destruct (B f fs len n (proj1 (proj1 C)) A _ Y) as [-> H].
   destruct (Unpack.separate _ _ _ _ _ F) as [[W M]|(h&M&Z)].
   + contradiction (W (proj1 (action _ _ _ _ _ _ _ _ _ _ _ D C T R A H L P M))).
   + destruct (action _ _ _ _ _ _ _ _ _ _ _ D C T R A H L P M) as [_ N0].
     exact (K _ _ _ _ (outcome_ok _ _ _ _ P M) N0 Z).
Qed.
Lemma fee J p : GradeTable.checks J->ensures J Charged p Charged Closed->
 ensures J Charged (Seq (issue charge [lit 3]) p) Open Closed.
Proof.
 intros C H. eapply GradeRules.seq;[|exact H].
 apply (GradeInvoke.direct _ _ _ _ (Some None) Open Charged Charged Charged);
 try reflexivity. intros s vs F. injection F as <-. exact (C (W 3)).
Qed.
