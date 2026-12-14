From Galette Require Import Base.
From Galette.HOL.src.list.src Require Import list.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Tight Tour VisitProof FeeTable Counters GlobalLoop Roll.
Open Scope N_scope.
Local Opaque rates price.
Fixpoint weight (xs : list funname) :=
 match xs with [] => 0 | f::l => price f + weight l end.
Theorem priced_path xs : Forall (locally_priced rates price) xs ->
 total rates xs <= weight (List.map fst xs).
Proof.
 intros A. induction A as [|[f p] xs H G IH];[reflexivity|].
 unfold locally_priced in H. cbn [total weight fst snd map] in *. lia.
Qed.
Theorem weighted_length fs : weight fs <= 1367253*LENGTH fs.
Proof.
 induction fs as [|f fs IH]; [reflexivity|]. pose proof (most f).
 cbn [weight]. rewrite !LENGTH_length in *. cbn [length]. lia.
Qed.
Definition names s k n := List.map fst (turns s k n).
Theorem sound_prices i s k n :
 ready i s -> total rates (turns s k n) <= weight (names s k n).
Proof.
 intro H. apply priced_path. apply priced.
 - cbn [code set_clock]. rewrite (ready_code _ _ H). exact complete_menu.
 - reflexivity.
Qed.
Definition CountBound n :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall s, ready i s ->
 forall k out events, coveredOutcome out -> Minimal s entryName k out events ->
 forall depth, LENGTH (names s k depth) <= n.
Theorem entries n : CountBound n -> EntryBudget (1374869 + 1367253*n).
Proof.
 intro A. apply loop_budget. intros i G s R k o e C M.
 exists 0%nat. intros d _. eapply N.le_trans;[exact (sound_prices i _ _ _ R)|].
 eapply N.le_trans;[apply weighted_length|]. apply N.mul_le_mono_l. exact (A i G s R k o e C M d).
Qed.
