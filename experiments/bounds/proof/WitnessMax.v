(** Measure a target without asking for a source-termination decision.
    Zero is the sentinel for a run that never halts. *)
From Galette Require Import Base.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.semantics.ffi Require Import ffi.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics SubmissionModel NatE Challenge Observations.
From InitE.Baseline Require Import Submission.
From Candidate Require Import Unrolled TightSpace TotalMachine Sharp FinitePeak Finite.
Open Scope N_scope.
From Candidate Require Import Exhaustive EveryBlock ExactMaximum Uniform CappedInputs Enumerate FunSize.
Local Opaque baselineSubmission extent gridSize.
Definition selected i :=
 if declaredGasLimit i <=? 200000000 then native baselineSubmission i else 0.
Fixpoint high (l:list InputBlob) :=
 match l with []=>0 |i::r=>N.max (selected i) (high r) end.
Theorem all_le l b : high l<=b <->
 forall i, In i l -> declaredGasLimit i<=200000000 -> native baselineSubmission i <= b.
Proof.
 induction l as [|i r IH].
 - split;[intros j L;contradiction|cbn [high];lia].
 - cbn [high]. rewrite N.max_lub_iff,IH. split.
   + intros [A B] j [<-|L] G;[|exact (B j L G)].
     unfold selected in A. apply N.leb_le in G. rewrite G in A. exact A.
   + intros H. split.
     * unfold selected. destruct (declaredGasLimit i <=? 200000000) eqn:E;[|lia].
       apply H;[left;reflexivity|apply N.leb_le,E].
     * intros j L. apply H;right;exact L.
Qed.
Definition grid (l:list InputBlob) := (forall i,In i l -> full i) /\ (forall i,full i -> In i l).
Theorem lift l b : grid l -> (high l<=b <->
 forall i,declaredGasLimit i<=200000000 -> native baselineSubmission i<=b).
Proof.
 intros [_ H]. rewrite all_le. split;[|intros A i _;apply A].
 intros A i G. destruct (full_rep i) as (j&L&Y&D).
 rewrite <- (host_only baselineSubmission j i D). exact (A j (H j L) ltac:(lia)).
Qed.
Definition native_time h n :=
 exists i, guestHostMemory i=h /\ declaredGasLimit i<=200000000 /\ native baselineSubmission i=n.
Lemma one : single native_time.
Proof.
 intros h n m (i&I&_&<-)(j&J&_&<-). apply host_only;congruence.
Qed.
Definition nativePeak := peak native_time.
Theorem minimal b : nativePeak<=b <->
 forall i,declaredGasLimit i<=200000000 -> native baselineSubmission i<=b.
Proof.
 split.
 - intros H i G. eapply N.le_trans;[|exact H].
   apply (proj1 (peak_spec _ one) (guestHostMemory i)). exists i;auto.
 - intros H. apply peak_least;[exact one|]. intros h n (i&_&G&<-). exact (H _ G).
Qed.
Theorem finite_max : exists l, count l=gridSize /\ grid l /\ high l=nativePeak.
Proof.
 destruct finite_cases as (l&N&A&B). exists l. split;[exact N|]. split;[exact (conj A B)|].
 apply N.le_antisymm.
 - apply (proj2 (lift l _ (conj A B))),minimal. reflexivity.
 - apply minimal,(proj1 (lift l _ (conj A B)));reflexivity.
Qed.
Theorem witness : exists i, full i /\ declaredGasLimit i<=200000000 /\ native baselineSubmission i=nativePeak.
Proof.
 destruct (proj2 (peak_spec _ one)) as [(h&i&D&G&H)|F].
 - destruct (full_rep i) as (j&L&Y&J). exists j;split;[exact L|].
   split;[lia|]. rewrite (host_only _ _ _ J). exact H.
 - exfalso. apply (F (guestHostMemory []) (native baselineSubmission [])).
   exists [];repeat split;vm_compute;discriminate.
Qed.
Theorem certificate : Certificate (priced baselineSubmission nativePeak) (finite nativePeak).
Proof.
 apply characterize. apply (proj1 (feasibility all_inputs _)).
 intros i o e (G&E&O&_).
 destruct (uniform all_inputs i o e (conj G (conj E (conj O I)))) as (n&_&H).
 exists (native baselineSubmission i). split.
 - exact (proj1 (minimal _) (N.le_refl _) i G).
 - exact (proj1 (Exhaustive.price _ _ _ _ _ H)).
Qed.
Theorem bounds : exactK<=nativePeak /\ nativePeak<=extent.
Proof.
 exact (conj (proj1 (characterize nativePeak) certificate)
  (proj2 (minimal extent) (fun i _ => Exhaustive.less baselineSubmission i))).
Qed.
Theorem two_clocks b : nativePeak<=b <->
 forall i,full i -> declaredGasLimit i<=200000000 ->
 halted baselineSubmission i extent=true -> halted baselineSubmission i b=true.
Proof.
 destruct finite_max as (l&_&[A B]&E). rewrite <- E,all_le. split.
 - intros H i L G Y. apply (proj1 (characterization _ _ _) (H _ (B _ L) G)). exists extent;assumption.
 - intros H i L G. apply characterization. intros (t&T).
   exact (H i (A _ L) G (Exhaustive.bounded _ _ _ T)).
Qed.
