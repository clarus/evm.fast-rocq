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
From Candidate Require Import Uniform Profile.
Definition Envelope (b:Phase->N) :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall s, ready i s ->
 forall k out events, coveredOutcome out -> Minimal s entryName k out events ->
 exists threshold, forall n, (threshold <= n)%nat ->
 forall p, snapshot (trace s k n) p <= b p.
Definition ProfileBudget (b:N) :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall s, ready i s ->
 forall k out events, coveredOutcome out -> Minimal s entryName k out events ->
 exists threshold, forall n, (threshold <= n)%nat ->
 combined (snapshot (trace s k n)) <= b.
Lemma all_ticks s k o e : Minimal s entryName k o e ->
 exists cutoff, forall n, (cutoff <= n)%nat ->
   k=combined (snapshot (trace s k n)).
Proof.
 intros M. destruct (exact_run _ _ _ _ M) as (x&D).
 exists x;intros n N. rewrite conservation. exact (D _ N).
Qed.
Theorem coincidence b : ProfileBudget b <-> worstSource<=b.
Proof.
 rewrite <- source_least,<- criterion. unfold ProfileBudget,TraceCap.
 setoid_rewrite conservation. reflexivity.
Qed.
Theorem cap b : Envelope b -> EntryBudget (combined b).
Proof.
 intros A. apply source_least,coincidence.
 intros i G s R k o e C M. destruct (A _ G _ R _ _ _ C M) as (x&H).
 exists x. intros n N. specialize (H n N).
 unfold combined. repeat apply N.add_le_mono; apply H.
Qed.
Definition eventsIn (p:Phase) (tag:Reason->bool) xs :=
 count_by (fun x=>x) (fun x=>Phase_beq p (cell x) && tag (snd x)) xs.
Definition once (r:Reason) := match r with Enter=>true|_=>false end.
Definition again (r:Reason) := match r with Iterate=>true|_=>false end.
Definition other (r:Reason) := match r with Explicit=>true|_=>false end.
Theorem per_phase p xs :
 cost p xs = eventsIn p once xs + eventsIn p again xs + eventsIn p other xs.
Proof.
 induction xs as [|[st []] xs IH];[reflexivity|..].
 all: unfold cost,eventsIn,count_by in *;cbn [List.filter snd once again other];
   destruct (Phase_beq p (cell _));cbn [andb];try rewrite !tickone;lia.
Qed.
