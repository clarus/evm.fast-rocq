From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Tight RankCost PlanProof FeeTable.
Open Scope N_scope.
Local Opaque rates.
Section UseDetector.
Variable det : @Detector HostMemory.
Variable quality : correct det.
Definition turns (s : state 64 HostMemory) k n :=
 walk det n false entryName (Call None entryName []) (set_clock k s).
Theorem minimal_charge i s k out e :
 ready i s -> Minimal s entryName k out e ->
 exists cutoff, forall n, (cutoff <= n)%nat ->
 k <= initial + total rates (turns s k n).
Proof.
 intros R (r&u&E&Z&_).
 pose proof (ready_code _ _ R) as G.
 pose proof (account det quality rates (Call None entryName [],set_clock k s) entryName) as H.
 cbn [snd fst code set_clock] in H. rewrite G in H.
 destruct (H verified) as (c&B). exists c. intros n N.
 specialize (B n N). rewrite E in B. cbn [snd Fees.base clock set_clock] in B.
 unfold turns. replace (1+rates entryName) with initial in B by (symmetry;exact initial_eq).
 lia.
Qed.
Definition LoopBudget budget :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall s, ready i s ->
 forall k out events, coveredOutcome out -> Minimal s entryName k out events ->
 exists threshold, forall n, (threshold <= n)%nat -> total rates (turns s k n) <= budget.
Theorem loop_budget b : LoopBudget b -> EntryBudget (1374869+b).
Proof.
 intros H i G s R k o e C M.
 destruct (H _ G _ R _ _ _ C M) as (x&D).
 destruct (minimal_charge _ _ _ _ _ R M) as (y&F).
 specialize (F (x+y)%nat ltac:(lia)). specialize (D (x+y)%nat ltac:(lia)).
 change initial with 1374869 in F. lia.
Qed.
End UseDetector.
