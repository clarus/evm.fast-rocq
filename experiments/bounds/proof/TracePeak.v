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
From Candidate Require Import Tight ChargedTrace TraceProof TraceRun.
From Candidate Require Import Uniform FinitePeak RollOption Pointwise Envelope Profile Buckets Dominance.
Definition depth (s:state 64 HostMemory) k :=
 select (fun n=>ticks (trace s k n)=k).
Definition record_of s k := trace s k (depth s k).
Lemma logged s k o e : Minimal s entryName k o e -> ticks (record_of s k)=k.
Proof.
 intros M. unfold record_of,depth. apply (select_spec (fun n=>ticks (trace s k n)=k)).
 destruct (exact_run _ _ _ _ M) as (n&H). exists n. symmetry. apply H;lia.
Qed.
Lemma stable s k o e n : Minimal s entryName k o e ->
 ticks (trace s k n)=k -> trace s k n=record_of s k.
Proof.
 intros M A. pose proof (logged _ _ _ _ M) as B. unfold record_of in *.
 destruct (Nat.le_ge_cases n (depth s k)).
 - exact (same_full _ _ _ _ _ M A _ H).
 - symmetry. exact (same_full _ _ _ _ _ M B _ H).
Qed.
Definition spent (p:Phase) : signal := fun s k=>snapshot (record_of s k) p.
Definition whole : signal := fun s k=>Profile.combined (fun p=>spent p s k).
Theorem all_phases s k o e : Minimal s entryName k o e -> whole s k=k.
Proof.
 intros M. change (Profile.combined (snapshot (record_of s k))=k).
 rewrite conservation. exact (logged _ _ _ _ M).
Qed.
Definition separate p := worst (spent p).
Theorem single_observation : worst whole=worstSource.
Proof.
 apply N.le_antisymm.
 - apply best. intros i G s R k o e C M. rewrite (all_phases _ _ _ _ M).
   exact (source_bound _ G _ R _ _ _ C M).
 - apply source_least. intros i G s R k o e C M.
   pose proof (point whole _ G _ R _ _ _ C M) as B. rewrite (all_phases _ _ _ _ M) in B. exact B.
Qed.
Lemma each p : separate p <= worstSource.
Proof.
 apply best. intros i G s R k o e C M.
 pose proof (source_bound _ G _ R _ _ _ C M).
 pose proof (all_phases _ _ _ _ M). unfold whole,Profile.combined in *;destruct p;lia.
Qed.
Theorem loss :
 worstSource<=Profile.combined separate /\ Profile.combined separate<=9*worstSource.
Proof.
 split.
 - rewrite <- single_observation. apply best. intros i G s R k o e C M.
   unfold whole,Profile.combined,separate. repeat apply N.add_le_mono; eapply point; eassumption.
 - unfold Profile.combined. pose proof (each Startup). pose proof (each Decode).
   pose proof (each HashTree). pose proof (each CheckBlock). pose proof (each FinalizeBlock).
   pose proof (each SystemTx). pose proof (each ReadTx). pose proof (each ApplyTx). pose proof (each Report). lia.
Qed.
Theorem envelope b : Buckets.Envelope b <-> forall p,separate p<=b p.
Proof.
 split.
 - intros H p. apply best. intros i G s R k o e C M.
   destruct (H _ G _ R _ _ _ C M) as (d&L).
   destruct (exact_run _ _ _ _ M) as (x&B).
   specialize (L (d+x)%nat ltac:(lia) p). rewrite (stable _ _ _ _ _ M (eq_sym (B (d+x)%nat ltac:(lia)))) in L. exact L.
 - intros H i G s R k o e C M. destruct (exact_run _ _ _ _ M) as (d&L).
   exists d;intros n N p. rewrite (stable _ _ _ _ _ M (eq_sym (L _ N))).
   exact (proj2 (best _ _) (H p) _ G _ R _ _ _ C M).
Qed.
