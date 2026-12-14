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
Definition signal := state 64 HostMemory -> N -> N.
Definition measures (p:signal) h q := exists i s k o e,
 guestHostMemory i=h /\ declaredGasLimit i <= 200000000 /\ ready i s /\
 coveredOutcome o /\ Minimal s entryName k o e /\ p s k=q.
Lemma unique p : single (measures p).
Proof.
 intros h n m (i&s&k&o&e&X&G&R&C&E&<-)
               (j&u&l&a&f&Y&B&T&D&L&<-).
 assert (s=u) by (apply (host_ready i j);congruence). subst u.
 assert (k=l) by (apply (one_price h);[exists i,s,o,e|exists j,s,a,f];auto).
 subst;reflexivity.
Qed.
Definition worst (p:signal) := peak (measures p).
Lemma point p : StageBudget p (worst p).
Proof.
 intros i G s R k o e C M. apply (proj1 (peak_spec _ (unique p)) (guestHostMemory i)).
 exists i,s,k,o,e;auto 8.
Qed.
Lemma best p b : StageBudget p b <-> worst p<=b.
Proof.
 split.
 - intros H. apply peak_least;[apply unique|]. intros h q (i&s&k&o&e&_&G&R&C&M&<-).
   exact (H _ G _ R _ _ _ C M).
 - intros H i G s R k o e C M. exact (N.le_trans _ _ _ (point _ _ G _ R _ _ _ C M) H).
Qed.
Definition jointPeak := worst joint.
Theorem sandwich :
 jointPeak <= worstSource - 1 /\ worstSource <= 15166606138 + jointPeak.
Proof.
 split.
 - apply best. intros i G s R k o e C M.
   pose proof (source_bound _ G _ R _ _ _ C M). pose proof (charged_once s k);lia.
 - apply source_least. intros i G s R k o e C M.
   pose proof (point joint _ G _ R _ _ _ C M) as B.
   pose proof (ImprovedBudget.top_bound _ _ _ _ _ R M).
   unfold jointPeak,joint in *;lia.
Qed.
Theorem combined :
 N.max (worst phaseA) (worst phaseB) <= jointPeak /\
 jointPeak <= worst phaseA + worst phaseB.
Proof.
 split.
 - apply N.max_lub;apply best; intros i G s R k o e C M;
   pose proof (point joint _ G _ R _ _ _ C M) as B;
   unfold jointPeak,joint in *;lia.
 - apply best. intros i G s R k o e C M.
   pose proof (point phaseA _ G _ R _ _ _ C M).
   pose proof (point phaseB _ G _ R _ _ _ C M).
   unfold joint;lia.
Qed.
Theorem realised_together : (exists h k, Uniform.pays h k) ->
 exists i s k o e, declaredGasLimit i <= 200000000 /\ ready i s /\
 coveredOutcome o /\ Minimal s entryName k o e /\ phaseA s k + phaseB s k=jointPeak.
Proof.
 intros (h&k&i&s&o&e&X&G&R&C&M).
 destruct (proj2 (peak_spec _ (unique joint))) as [(x&j&u&n&a&f&_&P&Q&U&V&Y)|Empty].
 - exists j,u,n,a,f;exact (conj P (conj Q (conj U (conj V Y)))).
 - exfalso. apply (Empty h (joint s k)). exists i,s,k,o,e;auto 8.
Qed.
