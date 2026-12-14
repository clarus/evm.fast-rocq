From Galette Require Import Base.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations.
From Galette.cakeml.pancake Require Import panLang.
From Candidate Require Import Source Fees Tight FeeTable FinalFees RankCost Totals StrideCorrect StridePlan.
Open Scope N_scope.
Local Opaque rates.
Theorem to_source a b :
 budget grouped starts a -> budget grouped single b ->
 EntryBudget (1374869+(a+b)).
Proof. apply combine,grouped_sound. Qed.
Theorem charged i s k out e :
 ready i s -> Minimal s entryName k out e ->
 exists cutoff, forall n, (cutoff <= n)%nat ->
 k <= 1374869 + total rates (turns grouped s k n).
Proof. exact (minimal_charge grouped grouped_sound _ _ _ _ _). Qed.
