(** Pay once for each phase. Gas in this file is the challenge field, with
    no assumption about its relation to transaction gas or system calls. *)
From Galette Require Import Base Classical.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.HOL.src.list.src Require Import list.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Uniform Tight FinitePeak Canonical Grid MinGas.
From Candidate Require Import Profile TracePeak Finite ExactMaximum EndToEnd Main SlimResult SlimScore.
Open Scope N_scope.
Definition rates r b :=
 forall p, LENGTH p=visible -> declaredGasLimit p<=200000000 ->
 forall w s, loaded p w s ->
 forall k o e, coveredOutcome o -> Minimal s entryName k o e ->
 Profile.combined (fun t=>spent t s k) <= b + r*declaredGasLimit p.
Theorem priced_profiles r b : rates r b <-> Linear r b.
Proof.
 split.
 - intros H i G s R k o e C M. destruct (to_bus i) as (p&w&L&Y&D).
   specialize (H p L ltac:(lia) w s (proj1 (start _ _ _ _ D) R) k o e C M).
   change (whole s k<=b+r*declaredGasLimit p) in H. rewrite (all_phases _ _ _ _ M) in H.
   pose proof (N.mul_le_mono_l _ _ r Y);lia.
 - intros H p L G w s R k o e C M. destruct (from_bus p w) as (i&Y&D).
   specialize (H i ltac:(lia) s (proj2 (start _ _ _ _ D) R) k o e C M).
   change (whole s k<=b+r*declaredGasLimit p). rewrite (all_phases _ _ _ _ M). rewrite Y in H;exact H.
Qed.
Theorem exact_requirement : value4 < referenceK <-> rates 0 cutoff4.
Proof.
 rewrite crosses4,source_least,priced_profiles,optimum,reserve_zero. reflexivity.
Qed.
Definition split (r b:Phase->N) :=
 forall p, LENGTH p=visible -> declaredGasLimit p<=200000000 ->
 forall w s, loaded p w s ->
 forall k o e, coveredOutcome o -> Minimal s entryName k o e ->
 forall t, spent t s k <= b t + r t*declaredGasLimit p.
Lemma grouped r b : split r b -> rates (combined r) (combined b).
Proof.
 intros H p L G w s R k o e C M.
 specialize (H p L G w s R k o e C M).
 unfold combined. repeat rewrite N.mul_add_distr_r.
 pose proof (H Startup). pose proof (H Decode). pose proof (H HashTree).
 pose proof (H CheckBlock). pose proof (H FinalizeBlock). pose proof (H SystemTx).
 pose proof (H ReadTx). pose proof (H ApplyTx). pose proof (H Report). lia.
Qed.
Theorem per_phase r b : split r b ->
 Certificate (priced baselineSubmission (price4 (combined b+200000000*combined r)))
 (finite (price4 (combined b+200000000*combined r))).
Proof.
 intro H. apply SlimResult.complete,MinGas.charge,priced_profiles,grouped,H.
Qed.
Definition charge_to (f:Phase->N) (t:Phase) := 5072256*f t.
Lemma accounting s k o e : Minimal s entryName k o e ->
 price4 k = 5186101 + combined (charge_to (fun t=>spent t s k)).
Proof.
 intro M. pose proof (all_phases _ _ _ _ M).
 rewrite SlimResult.linear. unfold whole,combined,charge_to in *;lia.
Qed.
Theorem pointwise i o e :
 declaredGasLimit i <= 200000000 ->
 sourceBehaviour i = Terminate o e -> coveredOutcome o ->
 forall s k, ready i s -> Minimal s entryName k o e ->
 Within (finite (5186101+combined (charge_to (fun t=>spent t s k))))
        (matchingExecutionAt baselineSubmission i o e).
Proof.
 intros G E C s k R M. rewrite <- (accounting _ _ _ _ M).
 exact (SlimResult.pointwise _ _ _ G E C _ _ R M).
Qed.
Theorem competitive r b : rates r b -> b+200000000*r<=cutoff4 ->
 exists n, n<referenceK /\ Certificate (priced baselineSubmission n) (finite n).
Proof.
 intros H L. exists (price4 (b+200000000*r)).
 split;[apply SlimResult.crosses,L|apply SlimResult.complete,MinGas.charge,priced_profiles,H].
Qed.
