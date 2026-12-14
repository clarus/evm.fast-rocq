(** Selected stages charge disjoint parts of the actual execution. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From InitE.Guest Require Import Ast GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Guest CertificateTable.
Open Scope hol_string_scope.
Open Scope N_scope.

From Candidate Require Import Tight FinitePeak.
From Candidate Require Import Uniform Tight FinitePeak ParseBreak Reduced RollOption.
From Candidate Require Import Uniform Tight FinitePeak RollOption Pointwise ImprovedBudget.
From Candidate Require Import SmartBudget Envelope.
Theorem sandwich :
 jointPeak <= worstSource - 1 /\ worstSource <= 5502930250 + jointPeak.
Proof.
 split;[exact (proj1 Envelope.sandwich)|].
 apply source_least. intros i G s R k o e C M.
 pose proof (point joint _ G _ R _ _ _ C M) as B.
 pose proof (SmartBudget.top_bound _ _ _ _ _ R M).
 unfold jointPeak,joint in *;lia.
Qed.
Definition limit := 748050309483875063583028649123.
Theorem joint_limit : StageBudget joint limit -> EntryBudget 748050309483875063588531579373.
Proof. rewrite best,source_least. unfold limit;fold jointPeak. pose proof sandwich;lia. Qed.
Theorem slack b : StageBudget joint b -> EntryBudget (5502930250+b).
Proof. rewrite best,source_least. fold jointPeak. pose proof sandwich;lia. Qed.
