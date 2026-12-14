From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Tight ChargedTrace TraceProof.
Open Scope N_scope.
Definition trace (s : state 64 HostMemory) k n :=
 walk n [] (Call None entryName []) (set_clock k s).
Theorem exact_run s k o e : Minimal s entryName k o e ->
 exists cutoff, forall n, (cutoff <= n)%nat -> k = ticks (trace s k n).
Proof.
 intros (r&u&E&Z&_).
 destruct (account (code s) (Call None entryName [],set_clock k s) [] eq_refl) as (c&B).
 exists c. intros n N. specialize (B n N). cbn [fst snd] in B. rewrite E in B.
 cbn [snd clock set_clock] in B. rewrite Z,N.add_0_r in B. exact B.
Qed.
Definition TraceCap (b:N) :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall s, ready i s ->
 forall k out events, coveredOutcome out -> Minimal s entryName k out events ->
 exists threshold, forall n, (threshold <= n)%nat -> ticks (trace s k n)<=b.
Theorem criterion b : TraceCap b <-> EntryBudget b.
Proof.
 split.
 - intros H i G s R k o e C M.
   destruct (H _ G _ R _ _ _ C M) as (x&D).
   destruct (exact_run _ _ _ _ M) as (y&F).
   rewrite (F (x+y)%nat ltac:(lia)). apply D;lia.
 - intros H i G s R k o e C M.
   destruct (exact_run _ _ _ _ M) as (y&F). exists y;intros n K.
   rewrite <- (F _ K);exact (H _ G _ R _ _ _ C M).
Qed.
