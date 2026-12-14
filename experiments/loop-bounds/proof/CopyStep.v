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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld ReturnCopy.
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



Lemma written Q m0 g s w k r t :ReturnCopy.protected Q m0 g->proper s->
 has_level (with_guard Q) Open k (image s)->has start (ReturnCopy.offset m0 g) s->
 has actual w s->0<w2n w<=ReturnCopy.count m0 g->run ReturnCopy.write_back s r t->
 r=None /\ has_level (with_guard Q) Open k (image t).
Proof.
 intros M P (n&(f&fs&C&H&->)&B&R) A W0 K E.
 destruct (Unpack.direct (Some None) _ _ _ _ _ P E) as (u&z&(vs&F&D)&T).
 destruct (ReturnCopy.arguments s f _ _ _ (proj1 (proj1 C)) A W0 F) as (y&->).
 destruct (ReturnCopy.effect _ _ _ _ _ _ _ _ _ _ M C H R K D) as [-> (j&I&L&J)].
 destruct T as [(v&_&->&->)|(H0&_)];[|contradiction].
 split;[reflexivity|]. exists j;split;[exact I|split;[lia|exact J]].
Qed.
Lemma choose Q m0 g s w k r t :ReturnCopy.protected Q m0 g->proper s->
 has_level (with_guard Q) Open k (image s)->has start (ReturnCopy.offset m0 g) s->
 has actual w s->w2n w<=ReturnCopy.count m0 g->run copy_if s r t->
 r=None /\ has_level (with_guard Q) Open k (image t).
Proof.
 intros M P I A W0 K E.
 destruct (nonzero_case _ _ _ _ _ _ E) as [[_ H]|(x&X&N&B)].
 - destruct (LoopCases.skip _ _ _ H) as [-> ->];auto.
 - pose proof (var _ _ _ W0) as Y. unfold gives in X,Y;rewrite Y in X;injection X as <-.
   refine (written _ _ _ _ _ _ _ _ M P I A W0 _ B).
   split;[|assumption]. destruct (N.eq_dec (w2n w) 0) as [T|];[|lia].
   exfalso;apply N. apply word_eq_w2n. rewrite natural by lia;exact T.
Qed.
Lemma read_size s r t :run copy_back s r t->exists w,gives s (read_child 128) w.
Proof.
 intros [E H];unfold copy_back in E;rewrite evaluate_unfold in E;cbn [evaluate_body OPT_MMAP] in E.
 destruct (eval s (ref size)) as [length0|];[|reject E].
 destruct (eval s (read_child 128)) as [v|] eqn:Y;[|reject E].
 destruct (FrameStore.atom_load _ _ _ Y) as [w ->];exists w;exact Y.
Qed.
Theorem transfer Q m0 g s k r t :ReturnCopy.protected Q m0 g->proper s->
 has_level (with_guard Q) Open k (image s)->output m0 g s->run copy_back s r t->
 r=None /\ has_level (with_guard Q) Open k (image t).
Proof.
 intros M P I [A L] E. destruct (read_size _ _ _ E) as [w W0].
 destruct (Reservoir.pure _ _ _ _ _ _ _ _ _ _ _ minimum P (var _ _ _ L) W0 E)
   as (v&u&C&K&X&F&H&->).
 assert (B:has_level (with_guard Q) Open k (image v)) by (rewrite K;exact I).
 pose proof (F start _ ltac:(discriminate) A) as D.
 assert (T:w2n (Saturating.low (read m0 (cont g) 80) w)<=ReturnCopy.count m0 g)
 by (rewrite small;unfold ReturnCopy.count;lia).
 exact (choose _ _ _ _ _ _ _ _ M C B D X T H).
Qed.
