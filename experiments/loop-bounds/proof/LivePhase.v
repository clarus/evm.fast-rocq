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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances MeterCall Quiet Rate Sweep Tables LocalRate Ledger MeasuredPhase InsertScan.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population LiveCost LiveCall LiveRate Boundaries.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Implicit Types (m:Table) (k n c:N).
Import LiveCost.

From Candidate Require Import ParseBreak RollOption FeeTable.
Definition estimate p k := spent (observe validation) p k.
Lemma later m x sh f args p n k :
 book m->(if validation f then enter (m f) else Some 0)=Some n->
 estimate p k->estimate (DecCall x sh f args p) (n+k).
Proof.
 intros M A B s L. cbn [observe].
 destruct (OPT_MMAP _ _) as [vs|] eqn:V0;[|apply N.le_0_l].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:G;[|apply N.le_0_l].
 destruct (clock s=?0) eqn:Z;[apply N.le_0_l|].
 fold (Meter.entry s loc).
 destruct (evaluate (q,Meter.entry s loc)) as [z u] eqn:J. apply N.add_le_mono.
 - unfold piece. destruct (validation f);[|apply N.le_0_l].
   destruct (m f) as [c|] eqn:F;[|discriminate A].
   change (Some (1+c)=Some n) in A. injection A as <-.
   pose proof (Successor.next _ _ _ _ L (Seen.invokeLet _ _ _ _ _ _ _ _ _ _ V0 G Z)) as H.
   pose proof (LiveCall.lookup _ _ _ _ _ _ _ _ _ (M _ _ F) (Seen.ok _ _ L) G H J) as K. change (clock s-clock u<=1+c);lia.
 - destruct z as [[| | | |v| | ]|];try apply N.le_0_l.
   destruct (_ && _)%bool eqn:R;[|apply N.le_0_l].
   exact (B _ (Successor.next _ _ _ _ L (Seen.resume _ _ _ _ _ _ _ _ _ _ _ _ V0 G Z J R))).
Qed.
Theorem scanned m : book m->forall p k,MeasuredPhase.scan m p=Some k->estimate p k.
Proof.
 intros M. induction p as [|x sh e q IH| | | | | |p A q B|e p A q B|e q IH| | |
 d f args|x sh f args q IH| | | | | | |];intros k Y;cbn [MeasuredPhase.scan] in Y.
 all: try solve [intros s L;cbn [observe];apply N.le_0_l].
 - intros s L. exact (Boundaries.declared _ _ _ _ _ _ (IH k Y) s L).
 - destruct (MeasuredPhase.scan m p) as [a|] eqn:F,(MeasuredPhase.scan m q) as [c|];inversion Y;subst.
   intros s L. exact (Boundaries.sequence _ _ _ _ _ (A _ eq_refl) (B _ eq_refl) s L).
 - destruct (MeasuredPhase.scan m p) as [a|],(MeasuredPhase.scan m q) as [c|];inversion Y;subst.
   intros s L. exact (Boundaries.branch _ _ _ _ _ _ (A _ eq_refl) (B _ eq_refl) s L).
 - intros s L;cbn [observe];unfold piece;destruct (validation f);[discriminate Y|apply N.le_0_l].
 - destruct (if validation f then enter (m f) else Some 0) as [a|] eqn:G;
   destruct (MeasuredPhase.scan m q) as [c|];inversion Y;subst.
   eapply later;[exact M|exact G|auto].
Qed.
Theorem validation_cost m k :book m->MeasuredPhase.scan m Reduced.entry=Some k->
 StageBudget phaseB k.
Proof.
 intros M H i G s P len o e C E. exact (scanned _ M _ _ H _ (Seen.start _ _ _ _ _ G P C E)).
Qed.
Definition todo := List.filter (fun f=>match inserted f with None=>true|_=>false end) FeeTable.ordering.
Definition vector xs := List.map (sweep (LocalRate.fee xs) todo inserted) planNames.
Definition pricing ds := Sweep.lookup (List.combine planNames ds).
Theorem checked xs ds : lives xs->vector xs=ds->book (pricing ds).
Proof.
 intros H K. eapply (LiveRate.menu (LocalRate.fee xs) todo planNames inserted);
 [exact (LiveRate.priced _ H)|exact (LiveCost.known _ inserted_ok)|].
 unfold snapshot. rewrite <-K;reflexivity.
Qed.
