(** Source semantics to a zero-residual clock witness, preserving outcome
    and observable events. No assumption on input length. *)
From Galette Require Import Base Classical.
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
Lemma host_state i j : guestHostMemory i = guestHostMemory j -> sourceInitialState i = sourceInitialState j.
Proof. unfold sourceInitialState,sourceFfi;intro H;rewrite H;reflexivity. Qed.
Lemma host_ready i j s u :
 guestHostMemory i = guestHostMemory j -> ready i s -> ready j u -> s=u.
Proof.
 intros E (d&G&H) (d'&G'&H'). rewrite (host_state i j E) in H.
 assert (d=d') by congruence. subst d'. rewrite H in H'. congruence.
Qed.
Lemma host_behaviour i j : guestHostMemory i = guestHostMemory j -> sourceBehaviour i = sourceBehaviour j.
Proof. intro E;unfold sourceBehaviour;rewrite (host_state _ _ E);reflexivity. Qed.
Lemma exact_consumption {F} (s:state 64 F) f k m o e r v :
 Minimal s f k o e -> Minimal s f m r v -> k<=m -> k=m.
Proof.
 intros (a&t&E&Z&C&_) (b&u&R&X&_) L.
 assert (Good : a<>Some TimeOut) by (intro Y;rewrite Y in C;exact C).
 pose proof (evaluate_add_clock_eq _ _ _ _ (m-k) (conj E Good)) as P.
 rewrite set_clock_set_clock in P. cbn [clock set_clock] in P.
 replace (k+(m-k)) with m in P by lia. rewrite R in P.
 injection P as _ H. subst u. cbn [clock set_clock] in X;lia.
Qed.
Definition pays h k := exists i s o e,
 guestHostMemory i=h /\ declaredGasLimit i <= 200000000 /\ ready i s /\
 coveredOutcome o /\ Minimal s entryName k o e.
Lemma one_price : single pays.
Proof.
 intros h k m (i&s&o&e&X&_&R&_&E) (j&u&r&v&Y&_&T&_&D).
 assert (s=u) by (apply (host_ready i j);congruence). subst u.
 destruct (N.le_ge_cases k m) as [L|L].
 - exact (exact_consumption _ _ _ _ _ _ _ _ E D L).
 - symmetry. exact (exact_consumption _ _ _ _ _ _ _ _ D E L).
Qed.
Definition worstSource := peak pays.
Theorem source_bound : EntryBudget worstSource.
Proof.
 intros i G s R k o e C M.
 apply (proj1 (peak_spec _ one_price) (guestHostMemory i)).
 exists i,s,o,e;auto.
Qed.
Theorem source_least b : EntryBudget b <-> worstSource <= b.
Proof.
 split.
 - intro B. apply peak_least;[exact one_price|]. intros h k (i&s&o&e&_&G&R&C&M).
   exact (B i G s R k o e C M).
 - intros H i G s R k o e C M. exact (N.le_trans _ _ _ (source_bound _ G _ R _ _ _ C M) H).
Qed.
