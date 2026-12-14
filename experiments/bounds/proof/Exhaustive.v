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
Definition bits := N.to_nat 251256143873.
Lemma radius : width bits=extent.
Proof. unfold width,bits. rewrite N2Nat.id;reflexivity. Qed.
Local Opaque bits extent baselineSubmission.
Section Score.
Variable sub : Submission.
Definition halted i n :=
 match fst (evaluate (machineConfig sub) (sourceFfi i) n (initialState sub i)) with
 | Halt _ => true | _ => false end.
Lemma halted_increases i a b : a<=b -> halted i a=true -> halted i b=true.
Proof.
 intros L. unfold halted.
 destruct (evaluate (machineConfig sub) (sourceFfi i) a (initialState sub i)) as [[] [post f]] eqn:E;
  try discriminate.
 rewrite (evaluate_clock_le _ _ _ _ _ _ _ _ E ltac:(discriminate) L). reflexivity.
Qed.
Lemma halted_zero i : halted i 0=false.
Proof. reflexivity. Qed.
Lemma bounded i n : halted i n=true -> halted i extent=true.
Proof.
 unfold halted at 1.
 destruct (evaluate (machineConfig sub) (sourceFfi i) n (initialState sub i)) as [[o| |] [post f]] eqn:E;
  try discriminate.
 intros _. destruct (short_run _ _ _ _ _ _ E) as (j&L&J).
 apply (halted_increases i j _ L). unfold halted. rewrite J;reflexivity.
Qed.
Definition native i := stopped (halted i) bits.
Theorem less i : native i<=extent.
Proof. rewrite <-radius. exact (ceiling _ (halted_increases i) bits (halted_zero i)). Qed.
Theorem characterization i n : native i<=n <-> ((exists t,halted i t=true) -> halted i n=true).
Proof.
 unfold native. rewrite (criterion _ (halted_increases i) bits n (halted_zero i)),radius.
 split;[intros H (t&T);apply H,(bounded _ _ T)|intros H Y;apply H;exists extent;assumption].
Qed.
Theorem first_halt i n : halted i n=true -> first (fun t=>halted i t=true) (native i).
Proof.
 intro H. split.
 - apply (proj1 (characterization i _) (N.le_refl _)). exists n;assumption.
 - intros t T. apply characterization. auto.
Qed.
Lemma host_only i j : guestHostMemory i=guestHostMemory j -> native i=native j.
Proof.
 intro D. unfold native,halted,sourceFfi. rewrite (host_input sub _ _ D),D;reflexivity.
Qed.
Theorem price i o e n : matchingExecutionAt sub i o e n ->
 first (matchingExecutionAt sub i o e) (native i).
Proof.
 intros (a&post&fin&H&M).
 assert (B:halted i n=true) by (unfold halted;rewrite H;reflexivity).
 destruct (first_halt i n B) as [Y P].
 split.
 - exists a,post,fin;split;[|assumption].
   apply (lift_halt _ _ _ _ _ _ _ _ H).
   unfold halted in Y. destruct (fst _);discriminate.
 - intros t (u&v&f&T&_). apply P. unfold halted;rewrite T;reflexivity.
Qed.
End Score.
