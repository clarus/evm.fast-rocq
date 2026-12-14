(** Nested path accounting. Costs after a cut are charged at the destination,
    exactly once. Calls recursively justify their own inline charge. *)
From Galette Require Import Base.
From Candidate Require Import Flow Intervals Slice.
Open Scope N_scope.

Definition bill (t : Bounds) (visits : list (N*N)) :=
 fold_right (fun k a => work t (fst k) (snd k) + a) 0 visits.
Lemma bill_app t l r : bill t (l++r) = bill t l + bill t r.
Proof.
 induction l; unfold bill in *; cbn [app fold_right]; lia.
Qed.

Inductive Walk (t : Bounds) : N -> list flow -> N -> list (N*N) -> Prop :=
| exit_at pc f rest : f <> Unchecked -> Walk t pc (f::rest) 1 []
| proceed pc f rest n v : (f = Next \/ exists d, f = Test d) ->
  Walk t (pc+4) rest n v -> Walk t pc (f::rest) (1+n) v
| take_branch pc f d rest n v : (f = Jump d \/ f = Test d) -> direct d = true ->
  Walk t (pc+d) (skipn (advance d) rest) n v -> Walk t pc (f::rest) (1+n) v
| enter_child pc d rest len cap n m v w :
  t (targetAt pc d) = Some cap -> work t (targetAt pc d) len <= cap ->
  Walk t (targetAt pc d) (region (targetAt pc d) len) m v ->
  Walk t (pc+4) rest n w ->
  Walk t pc (Jump d::rest) (1+m+n) (v++w)
| paid_child pc d rest len cap n m v w :
  t (targetAt pc d) = Some cap ->
  Walk t (targetAt pc d) (region (targetAt pc d) len) m v ->
  Walk t (pc+4) rest n w ->
  Walk t pc (Jump d::rest) (1+m+n) ((targetAt pc d,len)::(v++w))
| restart pc f rest dst len n v :
  f <> Unchecked -> Walk t dst (region dst len) n v ->
  Walk t pc (f::rest) (1+n) ((dst,len)::v).

Lemma positive_fee t pc f l : f <> Unchecked -> 1 <= fee t pc f l.
Proof.
 intro H; destruct f; try contradiction; unfold fee; try lia.
 destruct (t _); lia.
Qed.

Theorem walk_bound t pc xs n v : Walk t pc xs n v ->
 n <= upper t pc xs + bill t v.
Proof.
 intro H; induction H; rewrite price_cons.
 - pose proof (positive_fee t pc f (prices t (pc+4) rest) H). lia.
 - unfold upper in IHWalk; destruct H as [->|[d ->]]; unfold fee; lia.
 - rewrite jump_cost in IHWalk by assumption.
   destruct H as [->| ->]; unfold fee; [destruct (t (targetAt pc d))|]; lia.
 - rewrite bill_app. unfold fee. rewrite H. unfold work in H0.
   unfold upper in IHWalk2. lia.
 - change (1+m+n <= fee t pc (Jump d) (prices t (pc+4) rest) +
      (work t (targetAt pc d) len + bill t (v++w))).
   rewrite bill_app. unfold fee. rewrite H. unfold work. unfold upper in IHWalk2. lia.
 - pose proof (positive_fee t pc f (prices t (pc+4) rest) H).
   change (1+n <= fee t pc f (prices t (pc+4) rest) + (work t dst len + bill t v)).
   unfold work. lia.
Qed.
Definition Row3 := (N*(N*N))%type.
Definition check3 t (r : Row3) :=
 let '(pc,(len,cost)) := r in (work t pc len =? cost).
Lemma use3 t rs pc len cost n v :
 forallb (check3 t) rs = true -> In (pc,(len,cost)) rs ->
 Walk t pc (region pc len) n v -> n <= cost + bill t v.
Proof.
 intros A B H. rewrite forallb_forall in A. specialize (A _ B).
 cbn [check3] in A. apply N.eqb_eq in A. rewrite <- A. apply walk_bound; assumption.
Qed.
Print Assumptions walk_bound.
