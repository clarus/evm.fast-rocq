From Galette Require Import Base.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations.
From Galette.cakeml.pancake Require Import panLang.
From Candidate Require Import Source Fees Tight FeeTable FinalFees RankCost.
Open Scope N_scope.
Local Opaque rates.
Fixpoint charge_part (pred : funname -> bool -> bool) (xs:list Entry) :=
 match xs with [] => 0 | ((f,q),n)::xs =>
   (if pred f (reduce n) then amount n * fee rates q else 0)+charge_part pred xs end.
Definition starts (_:funname) (paid:bool) := paid.
Definition single (_:funname) (paid:bool) := negb paid.
Lemma separate xs : total rates xs = charge_part starts xs + charge_part single xs.
Proof.
 induction xs as [|[[f q] n] xs IH];[reflexivity|].
 cbn [total charge_part starts single]. unfold starts,single in *. destruct (reduce n);cbn [negb];lia.
Qed.
Definition budget (d:@Detector HostMemory) pred b :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall s, ready i s ->
 forall k out events, coveredOutcome out -> Minimal s entryName k out events ->
 exists threshold, forall n, (threshold <= n)%nat -> charge_part pred (turns d s k n) <= b.
Lemma components d a b :
 budget d starts a -> budget d single b -> LoopBudget d (a+b).
Proof.
 intros A B i G s R k o e C M.
 destruct (A _ G _ R _ _ _ C M) as (x&D).
 destruct (B _ G _ R _ _ _ C M) as (y&F).
 exists (x+y)%nat. intros n N. rewrite separate.
 apply N.add_le_mono;[apply D|apply F];lia.
Qed.
Theorem combine d a b :
 correct d -> budget d starts a -> budget d single b -> EntryBudget (1374869+(a+b)).
Proof.
 intros H A B. exact (loop_budget _ H _ (components _ _ _ A B)).
Qed.
