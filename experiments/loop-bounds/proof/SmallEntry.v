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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Stream Ledger Catalogue Counts Weights Four Classes Groups TinyWeights Bands Attach Wrapped MeasuredPhase.
From Candidate Require Import GasBilling FeeTable Reduced RollOption.
From Stdlib Require Import List.
Import ListNotations.
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope Upstream ClassRates ClassFollow SmallReserve SmallCall SmallCode SmallBook SmallTop .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances Knowledge CheckCode Bindings LayerBound .
Implicit Types (r z:option (panSem.result 64)).
Implicit Types (A:Sample) (e:exp 64).
Implicit Types (xs:list instance).

Implicit Types (E:Policy) (h:Info) (a b k n:N) (x:varname) (f:funname).
Import SmallReserve.
Import SmallCall.
Implicit Types (T:Rates).
Import SmallCode.
Import SmallBook SmallTop.


Theorem entry_bound D E b : estimate D E (routine guestFn_run_attempt) b ->
 estimate (schedule D) (schedule E) Reduced.entry b.
Proof.
 intros H.
 assert (E1:estimate (stage1 D) (stage1 E) (routine guestFn_attempt_l1) b).
 { refine (raised _ _ _ _ _ _ code_run_attempt H _). change (b+0=b);apply N.add_0_r. }
 assert (E2:estimate (stage2 D) (stage2 E) (routine guestFn_attempt_l2) b).
 { refine (raised _ _ _ _ _ _ code_attempt_l1 E1 _). change (b+0=b);apply N.add_0_r. }
 assert (E3:estimate (stage3 D) (stage3 E) (routine guestFn_attempt_l3) b).
 { refine (raised _ _ _ _ _ _ code_attempt_l2 E2 _). change (b+0=b);apply N.add_0_r. }
 assert (E4:estimate (stage4 D) (stage4 E) (routine guestFn_attempt_l4) b).
 { refine (raised _ _ _ _ _ _ code_attempt_l3 E3 _). change (b+0=b);apply N.add_0_r. }
 assert (E5:estimate (stage5 D) (stage5 E) (routine guestFn_attempt_l5) b).
 { refine (raised _ _ _ _ _ _ code_attempt_l4 E4 _). change (b+0=b);apply N.add_0_r. }
 assert (E6:estimate (stage6 D) (stage6 E) (routine guestFn_attempt_l6) b).
 { refine (raised _ _ _ _ _ _ code_attempt_l5 E5 _). change (b+0=b);apply N.add_0_r. }
 assert (E7:estimate (stage7 D) (stage7 E) (routine guestFn_attempt_l7) b).
 { refine (raised _ _ _ _ _ _ code_attempt_l6 E6 _). change (b+0=b);apply N.add_0_r. }
 assert (E8:estimate (stage8 D) (stage8 E) (routine guestFn_verify_stateless_new_payload) b).
 { refine (raised _ _ _ _ _ _ code_attempt_l7 E7 _). change (b+0=b);apply N.add_0_r. }
 assert (E9:estimate (schedule D) (schedule E) Reduced.entry b).
 { refine (raised _ _ _ _ _ _ code_verify_stateless_new_payload E8 _). change (b+0=b);apply N.add_0_r. }
 exact E9.
Qed.
Definition fixed_cost xs k := cost (SmallBook.limits xs k) (routine guestFn_run_attempt).
Definition pending xs k:=debt (SmallBook.unpaid xs k).
Local Opaque SmallBook.limits SmallBook.unpaid route_for.
Theorem reduce xs k:lives xs->forall i,declaredGasLimit i<=200000000 ->
 forall s,ready i s->forall b o evs,coveredOutcome o->Minimal s entryName b o evs->
 LayerBound.smallTurns s b<=fixed_cost xs k+pending xs k s b.
Proof.
 intros M i G s P b o e C H.
 pose proof (see _ _ _ (Upstream.clear_route small) (SmallBook.correct _ k M) (routine guestFn_run_attempt)) as L.
 exact (entry_bound _ _ _ L _ (Seen.start _ _ _ _ _ G P C H)).
Qed.
Theorem enough xs k a b:lives xs->fixed_cost xs k+a<=b->
 StageBudget (pending xs k) a->StageBudget LayerBound.smallTurns b.
Proof.
 intros M A Z i G s P n o e C H.
 eapply N.le_trans;[exact (reduce _ k M _ G _ P _ _ _ C H)|].
 eapply N.le_trans;[|exact A]. apply N.add_le_mono_l. exact (Z _ G _ P _ _ _ C H).
Qed.
