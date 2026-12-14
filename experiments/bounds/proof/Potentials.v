(** Forward portions of reduced RISC-V executions. A portion stops at
    any indirect jump, back edge or exit from the known code window. *)
From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From InitE.Target Require Import ReducedTypes ReducedStep ReducedUpperJump
 ReducedStateOps ReducedMemory ReducedMode.
From Candidate Require Import Flow Edges Intervals.
Open Scope N_scope.

Definition stride (s u : riscv_state) := w2n (word_sub (PC u) (PC s)).
Definition regular f :=
 match f with Test d | Jump d => d < 2^64 | Unchecked => False | _ => True end.
Definition instruction_at s f :=
 exists a b c d,
   bytes_here s a b c d /\ class4 a b c d = f /\
   in32BitMode (writeSkip (n2w 4) s) = (false,writeSkip (n2w 4) s) /\
   NextFetch s = None.
Lemma stride_eq s u d : d < 2^64 ->
 PC u = word_add (PC s) (n2w d) -> stride s u = d.
Proof.
 intros H E. unfold stride; rewrite E,WORD_ADD_COMM,WORD_ADD_SUB,w2n_n2w.
 apply N.mod_small; exact H.
Qed.
Lemma step_cases f s u :
 instruction_at s f -> NextRISCV s = Some u -> regular f -> f <> Indirect ->
 (stride s u = 4 /\ (f = Next \/ exists d, f = Test d)) \/
 (f = Jump (stride s u) \/ f = Test (stride s u)).
Proof.
 intros (a&b&c&d&B&G&M&H) E R D.
 pose proof (machine_edge s u a b c d B M H E) as L. rewrite G in L.
 destruct f as [|k|k| |]; cbn [regular] in R; cbn [step_edge] in L.
 - left; split; [apply stride_eq; [reflexivity|exact L]|auto].
 - right; rewrite (stride_eq _ _ _ R L); auto.
 - destruct L as [L|L].
   + left; split; [apply stride_eq; [reflexivity|exact L]|right; exists k; reflexivity].
   + right; rewrite (stride_eq _ _ _ R L); auto.
 - contradiction.
 - contradiction.
Qed.

Inductive Segment : list flow -> riscv_state -> riscv_state -> N -> Prop :=
| last_step f rest s u : regular f -> instruction_at s f -> NextRISCV s = Some u ->
   Segment (f::rest) s u 1
| follow f rest s u v n :
   regular f -> instruction_at s f -> NextRISCV s = Some u ->
   f <> Indirect -> direct (stride s u) = true ->
   Segment (skipn (advance (stride s u)) rest) u v n ->
   Segment (f::rest) s v (1+n).

Theorem segment_bound xs s u n : Segment xs s u n ->
 forall pc, n <= upper empty pc xs.
Proof.
 intro H; induction H; intro pc; rewrite price_cons.
 - destruct f; try contradiction; unfold fee,empty; lia.
 - destruct (step_cases f s u H0 H1 H H2) as [[E [G|[d G]]]|[G|G]]; subst f.
   + rewrite E in IHSegment. specialize (IHSegment (pc+4)).
     change (n <= hd 0 (prices empty (pc+4) rest)) in IHSegment.
     unfold fee; lia.
   + rewrite E in IHSegment. specialize (IHSegment (pc+4)).
     change (n <= hd 0 (prices empty (pc+4) rest)) in IHSegment.
     unfold fee; lia.
   + specialize (IHSegment (pc+stride s u)). rewrite jump_cost in IHSegment by assumption.
     cbn [fee empty]. lia.
   + specialize (IHSegment (pc+stride s u)). rewrite jump_cost in IHSegment by assumption.
     unfold fee; lia.
Qed.
Definition peak t pc xs := fold_right N.max 0 (prices t pc xs).
Lemma nth_peak (xs : list N) j : nth j xs 0 <= fold_right N.max 0 xs.
Proof.
 revert j; induction xs; intros [|j]; cbn [nth fold_right]; try lia.
 specialize (IHxs j); lia.
Qed.
Theorem any_entry_bound xs j s u n : Segment (skipn j xs) s u n ->
 forall pc, n <= peak empty pc xs.
Proof.
 intros H pc. pose proof (segment_bound _ _ _ _ H (pc+4*N.of_nat j)) as L.
 rewrite price_skip in L. eapply N.le_trans; [exact L|apply nth_peak].
Qed.
Print Assumptions any_entry_bound.
