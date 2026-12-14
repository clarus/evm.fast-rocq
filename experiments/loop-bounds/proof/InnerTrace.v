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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit Stream Syntax Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
Import FrameFields Quartet Buffer ByteView WordData.
Implicit Types (i j k len high level low count:N) (big:bool).
Import Degree CellVars.
Import Degree CellVars WordData.
Import CellCall WordData.
Implicit Types (off db:N) (coef:v 64).
Import Degree CellVars CellCall Quartet WordData.
Implicit Types (lead linv:v 64).
Import Leading.
Implicit Types (gate:N) (quot:word 64).
Import EuclidCode.
Import EuclidCode Degree Leading.
Import LongDivision.
Import EuclidCode LongDivision.

Definition size := 2^256.
Definition cap := 12*size.
Definition observed s count := forall fuel,tally fuel test inner_body Population.single s<=count.
Lemma held s a b quot gate big lead linv level k :
 current a b quot gate big lead linv level k s ->gate<=13->
 Contract.test s test (gate<=?level) /\ level<=13 /\ k<size.
Proof.
 intros [[[A [B [C [D E]]]] H] [_ [_ [M <-]]]] K. pose proof (proj1 M) as T.
 split;[exact (DegreeSigned.compared _ _ _ H D T K)|split;[exact T|apply Quartet.line]].
Qed.
Lemma no_test s : Contract.test s test false->observed s 0.
Proof.
 intros H fuel;destruct fuel;[reflexivity|]. cbn [tally];unfold Contract.test in H;rewrite H;reflexivity.
Qed.
Lemma again s u count : Contract.test s test true->evaluate (inner_body,dec_clock s)=(None,u)->
 observed u count ->observed s (1+count).
Proof.
 intros H E C fuel. destruct fuel;[apply N.le_0_l|]. cbn [tally];unfold Contract.test in H;rewrite H.
 cbn beta iota. change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true.
 destruct (clock s=?0);[apply N.le_0_l|]. rewrite E;exact (proj1 (N.add_le_mono_l _ _ 1) (C fuel)).
Qed.
Definition exit_state a b quot gate big lead linv t :=
 exists low k,current a b quot gate big lead linv low k t /\ low<gate.
Theorem trace a b quot gate big lead linv s level k r t :
 geometry a b quot->2<=gate<=13->proper s->
 current a b quot gate big lead linv level k s->run inner s r t->
 r=None /\ CellVars.apart [d0] s t /\ exit_state a b quot gate big lead linv t /\
 exists count,Segment.bill size gate (Leading.relation a big lead linv) level k count /\ observed s count.
Proof.
 intros A G. remember (clock s) as len eqn:J. revert s level k J.
 induction len as [len IH] using (well_founded_induction N.lt_wf_0).
 intros s level k J P I E. destruct (held _ _ _ _ _ _ _ _ _ _ I (proj2 G)) as [K [B T]].
 destruct (gate<=?level) eqn:L.
 - apply N.leb_le in L. destruct (LoopCases.enter _ _ _ _ _ K E) as (z&u&F&Y).
   assert (R:range gate level) by (unfold range;lia).
   pose proof (InnerStep.step (dec_clock s) a b quot gate level linv z u A R (proj1 I) P F) as D.
   pose proof (LongDivision.leads a b quot gate big lead linv level k (dec_clock s) z u A R I D
     (ByteView.order _ _ _ _ F)) as (low&k1&U&W0).
   destruct D as [-> [M _]].
   assert (Z:clock s<>0).
   { intros X;destruct E as [E H];unfold inner in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
     unfold Contract.test in K. rewrite K,X in E;reject E. }
   pose proof (evaluate_clock _ _ _ _ (proj1 F)) as CL;cbn [clock dec_clock set_clock] in CL.
   destruct (IH (clock u) ltac:(lia) u _ _ eq_refl (outcome_ok _ (dec_clock s) _ _ P F) U Y)
     as [-> [V0 [X (count&H&N0)]]].
   split;[reflexivity|split;[exact (CellVars.join _ s _ _ M V0)|split;[exact X|exists (1+count)]]].
   split;[|exact (again _ _ _ K (proj1 F) N0)].
   exact (Segment.step _ _ _ (Leading.single a big lead linv (proj1 A)) _ _ _ _ _ L T H W0).
 - apply N.leb_gt in L. destruct (LoopCases.leave _ _ _ _ _ K E) as [-> ->].
   split;[reflexivity|split;[apply CellVars.same;reflexivity|split;[exists level,k;auto|]]].
   exists 0;split;[apply Segment.start,L|apply no_test,K].
Qed.
Theorem bound a b quot gate big lead linv s level k r t :
 geometry a b quot->2<=gate<=13->proper s->
 current a b quot gate big lead linv level k s->run inner s r t->
 r=None /\ CellVars.apart [d0] s t /\ exit_state a b quot gate big lead linv t /\ observed s cap.
Proof.
 intros A G P I E. destruct (trace _ _ _ _ _ _ _ _ _ _ _ _ A G P I E) as [-> [M [V0 (count&B&H)]]].
 split;[reflexivity|split;[exact M|split;[exact V0|]]].
 intros fuel. eapply N.le_trans;[exact (H fuel)|].
 eapply N.le_trans;[exact (Segment.limit _ _ _ (Leading.single a big lead linv (proj1 A)) _ _ _ B)|].
 pose proof (proj1 (proj2 (held _ _ _ _ _ _ _ _ _ _ I (proj2 G)))).
 unfold cap;apply N.mul_le_mono_r;lia.
Qed.
