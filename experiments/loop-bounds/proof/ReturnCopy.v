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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Triple Carried.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld.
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
Implicit Types (Q:World->list Pair->Prop) (i j:N) (e:exp 64) (key:varname).
Import Saturating.
Import Reservoir.
Import Spill.
Import StateGas CoreWrites.
Import InheritCode.
Import RefundChoice.
Import InheritCost.
Import FinishCode.
Import FinishLocals.


Import FinishGrade.


Definition base m f :=read m (exec f) 24.
Definition offset m0 g :=read m0 (cont g) 72.
Definition count m0 g :=w2n (read m0 (cont g) 80).
Definition target m f m0 g :=word_add (base m f) (offset m0 g).
Definition room m f m0 g width :=
 w2n (offset m0 g)+count m0 g<=width /\ width+32<2^64.
Definition protected Q m0 g :=forall m f fs,
 chain m f fs->Q m (f::fs)->ready m->0<count m0 g->
 exists width,PushCode.storage (f::fs) (base m f) width /\ room m f m0 g width /\
 (forall m1,FrameFields.reg m1=FrameFields.reg m->
    Buffer.limited (base m f) width (mem m) (mem m1)->Q m1 (f::fs)).
Lemma bounds m f m0 g width n :room m f m0 g width->Buffer.area (base m f) width->
 n<=count m0 g->PaintLoop.in_bounds (base m f) width (target m f m0 g) n.
Proof.
 intros [L K] A H. pose proof (proj1 A) as B.
 assert (D:w2n (target m f m0 g)=w2n (base m f)+w2n (offset m0 g)).
 { unfold target,word_add. rewrite w2n_n2w,N.mod_small;[reflexivity|change (dimword 64) with (2^64);lia]. }
 split;[split;[exact A|split;lia]|lia].
Qed.
Lemma effect Q m0 g s f fs x y r t :protected Q m0 g->chain (image s) f fs->
 Q (image s) (f::fs)->ready (image s)->0<w2n x<=count m0 g->
 from s copy [V (target (image s) f m0 g);V y;V x] r t->
 r=Reservoir.ok /\ has_level (with_guard Q) Open (total (image s) (f::fs)) (image t).
Proof.
 intros M C H R [T F] E.
 destruct (M _ _ _ C H R ltac:(lia)) as (width&[A B]&L&D).
 pose proof (bounds _ _ _ _ _ _ L A F) as U.
 assert (Z:W (w2n x)=x) by (unfold W;apply n2w_w2n).
 pose proof (PaintEffect.inside _ _ _ y _ s r t U) as K. rewrite Z in K.
 destruct (K E) as [-> [G [_ I]]].
 assert (P:FrameFields.reg (image t)=FrameFields.reg (image s)) by exact G.
 assert (S:PushWorld.same_key (image s) (image t)).
 { intros key _ w X;unfold ptr;rewrite P;exact X. }
 destruct (PushWorld.guarded _ _ _ _ C R S (PushWorld.protect (image s) (image t) _ _ _ B I)) as [Y [W0 J]].
 split;[reflexivity|]. exists (total (image s) (f::fs)).
 split;[exists f,fs;split;[exact Y|split;[exact (D _ P I)|symmetry;exact J]]|split;[reflexivity|exact W0]].
Qed.
Lemma address s f x v :ptr (image s) ev (exec f)->has start x s->eval s dest=Some v->
 v=V (word_add (base (image s) f) x).
Proof.
 intros P A E. destruct (FrameStore.sum _ _ _ _ E) as (u&w&U&W0&K).
 pose proof (FrameStore.scalar s _ _ _ _ P U) as R.
 change (eval s (ref start)=Some (V x)) in A. unfold gives in W0;rewrite A in W0.
 injection W0 as <-;injection R as ->;exact K.
Qed.
Definition write_back :=issue copy [dest;FrameCode.field ev 144;ref actual].
Lemma arguments s f x w vs :ptr (image s) ev (exec f)->has start x s->has actual w s->
 OPT_MMAP (eval s) [dest;FrameCode.field ev 144;ref actual]=Some vs->
 exists y,vs=[V (word_add (base (image s) f) x);V y;V w].
Proof.
 intros P A H E. cbn [OPT_MMAP] in E.
 destruct (eval s dest) as [u|] eqn:U;[|discriminate E].
 destruct (eval s (FrameCode.field ev 144)) as [v|] eqn:V0;[|discriminate E].
 change (eval s (ref actual)=Some (V w)) in H. rewrite H in E.
 rewrite (address _ _ _ _ P A U),(FrameStore.scalar _ _ _ _ _ P V0) in E.
 injection E as <-;eexists;reflexivity.
Qed.
