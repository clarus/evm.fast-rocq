(** Minimal eligible gas is taken over all inputs yielding one host view.
    Taking it on a representative is sound even for malformed offsets. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.list.src Require Import list.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Uniform Tight FinitePeak Canonical Grid.
Open Scope N_scope.
Definition possible h g :=
 exists i, guestHostMemory i=h /\ declaredGasLimit i=g.
Definition bill h := select (first (possible h)).
Lemma bill_exact i : first (possible (guestHostMemory i)) (bill (guestHostMemory i)).
Proof.
 unfold bill. apply (select_spec (first (possible (guestHostMemory i)))),first_exists. exists (declaredGasLimit i),i;auto.
Qed.
Lemma no_overcharge i : bill (guestHostMemory i)<=declaredGasLimit i.
Proof. apply (proj2 (bill_exact i)). exists i;auto. Qed.
Lemma cheapest i : exists p w, LENGTH p=visible /\ guestHostMemory i=bus p w /\
 declaredGasLimit p = bill (guestHostMemory i).
Proof.
 destruct (bill_exact i) as [(j&D&G) H].
 destruct (to_bus j) as (p&w&L&Y&B). exists p,w.
 split;[exact L|]. split;[congruence|]. apply N.le_antisymm;[lia|].
 apply H. destruct (from_bus p w) as (m&U&E). exists m;split;congruence.
Qed.
Definition deficit r h y := exists k, pays h k /\ k-r*bill h=y.
Lemma unique r : single (deficit r).
Proof.
 intros h n m (k&H&<-)(j&G&<-). rewrite (one_price _ _ _ H G);reflexivity.
Qed.
Definition reserve r := peak (deficit r).
Definition Linear r b :=
 forall i, declaredGasLimit i<=200000000 ->
 forall s, ready i s ->
 forall k o e, coveredOutcome o -> Minimal s entryName k o e ->
 k <= b + r*declaredGasLimit i.
Theorem optimum r b : Linear r b <-> reserve r <= b.
Proof.
 split.
 - intros H. apply peak_least;[apply unique|].
   intros h y (k&(i&s&o&e&<-&G&R&C&M)&<-).
   destruct (proj1 (bill_exact i)) as (j&D&J).
   assert (Rj:ready j s) by (unfold ready;rewrite (host_state _ _ D);exact R).
   pose proof (no_overcharge i). specialize (H j ltac:(lia) s Rj k o e C M). rewrite J in H;lia.
 - intros B i G s R k o e C M.
   assert (L:k-r*bill (guestHostMemory i)<=reserve r).
   { apply (proj1 (peak_spec _ (unique r)) (guestHostMemory i)).
     exists k;split;[exists i,s,o,e;auto|reflexivity]. }
   pose proof (N.mul_le_mono_l _ _ r (no_overcharge i));lia.
Qed.
Lemma reserve_zero : reserve 0=worstSource.
Proof.
 assert (H:forall b,reserve 0<=b <-> worstSource<=b).
 { intro b. rewrite <-optimum,<-source_least. unfold Linear,EntryBudget.
   split;intros T i G s R k o e C M;specialize (T _ G _ R _ _ _ C M);lia. }
 apply N.le_antisymm;apply H;reflexivity.
Qed.
Theorem slope r t : r<=t -> reserve t<=reserve r /\
 reserve r+200000000*r<=reserve t+200000000*t.
Proof.
 intro L. split.
 - apply optimum. intros i G s R k o e C M.
   pose proof (proj2 (optimum r _) (N.le_refl _) _ G _ R _ _ _ C M).
   pose proof (N.mul_le_mono_r _ _ (declaredGasLimit i) L);lia.
 - assert (B:reserve r<=reserve t+200000000*(t-r)).
   { apply optimum. intros i G s R k o e C M.
     pose proof (proj2 (optimum t _) (N.le_refl _) _ G _ R _ _ _ C M).
     pose proof (N.mul_le_mono_r _ _ (t-r) G) as D.
     rewrite N.mul_sub_distr_l in D. rewrite (N.mul_comm (declaredGasLimit i) t),
       (N.mul_comm (declaredGasLimit i) r) in D;lia. }
   lia.
Qed.
Theorem charge r b : Linear r b -> EntryBudget (b+200000000*r).
Proof.
 rewrite optimum,source_least. pose proof (proj2 (slope 0 r (N.le_0_l _))).
 rewrite reserve_zero in H;lia.
Qed.
