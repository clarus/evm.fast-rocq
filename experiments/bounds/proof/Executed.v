(** Nested traces of actual nonterminal evaluator ticks. Intraprocedural
    transfer follows from the decoder. PC alignment, the contents read at
    each fetch, and the structure of nested calls are trace obligations. *)
From Galette Require Import Base.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From InitE.InitE Require Import SubmissionModel.
From InitE.Target Require Import ReducedTypes.
From Candidate Require Import Flow Potentials Intervals Slice Accounting Synthesis Instruction.
Open Scope N_scope.

Section Paths.
Context {F : Type} (sub : Submission) (io : ffi_state F) (t : Bounds) (r : reserve).

Inductive Executed : N -> list flow -> riscv_state -> riscv_state -> N -> list Event -> Prop :=
| until pc f rest s u :
 live sub io pc f s u -> Executed pc (f::rest) s u 1 []
| straight pc f rest s u v n cuts :
 live sub io pc f s u -> f <> Indirect -> direct (stride s u) = true ->
 Executed (pc+stride s u) (skipn (advance (stride s u)) rest) u v n cuts ->
 Executed pc (f::rest) s v (1+n) cuts
| call pc d rest s u v w m n a b len cap :
 live sub io pc (Jump d) s u ->
 t (targetAt pc d) = Some cap -> revised t r (targetAt pc d) len <= cap ->
 Executed (targetAt pc d) (region (targetAt pc d) len) u v m a ->
 Executed (pc+4) rest v w n b ->
 Executed pc (Jump d::rest) s w (1+m+n) (a++b)
| again pc f rest s u v n dst len cuts :
 live sub io pc f s u ->
 Executed dst (region dst len) u v n cuts ->
 Executed pc (f::rest) s v (1+n) (cut pc dst len::cuts).

Lemma known pc f s u : live sub io pc f s u -> f <> Unchecked.
Proof. intros (_&_&R&_). destruct f; unfold regular in R; congruence. Qed.
Lemma erase pc xs s u n v : Executed pc xs s u n v -> Run t r pc xs n v.
Proof.
 intros P. induction P.
 - apply stop_at. eapply known;eassumption.
 - destruct (projected _ _ _ _ _ _ H H0) as [[S A]|B].
   + rewrite S in IHP. apply along; [exact A|exact IHP].
   + eapply taken; eassumption.
 - eapply nested; eassumption.
 - eapply resume; [eapply known; eassumption|assumption].
Qed.
Lemma genuine pc xs s u n v : Executed pc xs s u n v -> Chain sub io s n io u.
Proof.
 intros P. induction P; destruct H as (_&_&_&_&_&O).
 - exact (tick sub io s u io 0 u io O (zero sub io u)).
 - replace (1+n) with (N.succ n) by lia. eapply tick; eassumption.
 - replace (1+m+n) with (N.succ (m+n)) by lia.
   eapply tick; [exact O|]. eapply chain_join; eassumption.
 - replace (1+n) with (N.succ n) by lia. eapply tick; eassumption.
Qed.
Theorem executed_budget pc xs s u n v : Executed pc xs s u n v ->
 n <= potential t r pc xs + total t r v /\
 forall k, evaluate (machineConfig sub) io (k+n) s = evaluate (machineConfig sub) io k u.
Proof.
 intro H. split.
 - exact (amortized _ _ _ _ _ _ (erase _ _ _ _ _ _ H)).
 - exact (chain_eval _ _ _ _ _ _ (genuine _ _ _ _ _ _ H)).
Qed.
End Paths.
Print Assumptions executed_budget.
