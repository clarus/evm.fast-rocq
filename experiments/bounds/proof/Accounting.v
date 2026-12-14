(** Increasing a potential inside a loop can charge its exit only once.
    The price of re-entry is the excess at its destination. *)
From Galette Require Import Base.
From Candidate Require Import Flow Intervals Slice Tolls.
Open Scope N_scope.
Definition reserve := N -> N.
Definition toll (r : reserve) pc destCost := (1+destCost) - N.max 1 (r pc).
Fixpoint raised t (r : reserve) pc (xs : list flow) : list N :=
 match xs with [] => [] | f::rest =>
 let l := raised t r (pc+4) rest in N.max (r pc) (fee t pc f l) :: l
 end.
Definition potential t r pc xs := hd 0 (raised t r pc xs).
Definition revised t r pc bytes := potential t r pc (region pc bytes).
Lemma potential_cons t r pc f rest :
 potential t r pc (f::rest) = N.max (r pc) (fee t pc f (raised t r (pc+4) rest)).
Proof. reflexivity. Qed.
Lemma potential_skip t r n pc xs :
 potential t r (pc+4*N.of_nat n) (skipn n xs) = nth n (raised t r pc xs) 0.
Proof.
 revert pc xs; induction n as [|n IH]; intros pc xs.
 - replace (pc+4*N.of_nat 0) with pc by lia. destruct xs; reflexivity.
 - destruct xs as [|x xs]; [reflexivity|].
   replace (pc+4*N.of_nat (S n)) with (pc+4+4*N.of_nat n) by lia.
   exact (IH (pc+4) xs).
Qed.
Lemma jump_potential t r pc d rest : direct d = true ->
 potential t r (pc+d) (skipn (advance d) rest) =
 forwardCost d (raised t r (pc+4) rest).
Proof.
 intro H; unfold forwardCost; rewrite H.
 rewrite <- potential_skip; f_equal. unfold direct in H.
 apply Bool.andb_true_iff in H as [G E]. apply Bool.andb_true_iff in G as [G _].
 apply N.leb_le in G. apply N.eqb_eq in E.
 unfold advance; rewrite N2Nat.id. pose proof (N.div_mod d 4 ltac:(lia)); lia.
Qed.
Record Event := cut { origin : N; destination : N; bytes : N }.
Definition chargeEdge t r e :=
 toll r (origin e) (revised t r (destination e) (bytes e)).
Definition total t r (v : list Event) :=
 fold_right (fun e a => chargeEdge t r e + a) 0 v.
Lemma total_app t r l m : total t r (l++m) = total t r l + total t r m.
Proof. induction l; unfold total in *; cbn [app fold_right]; lia. Qed.

Inductive Run (t : Bounds) (r : reserve) : N -> list flow -> N -> list Event -> Prop :=
| stop_at pc f rest : f <> Unchecked -> Run t r pc (f::rest) 1 []
| along pc f rest n v : (f = Next \/ exists d, f = Test d) ->
  Run t r (pc+4) rest n v -> Run t r pc (f::rest) (1+n) v
| taken pc f d rest n v : (f = Jump d \/ f = Test d) -> direct d = true ->
  Run t r (pc+d) (skipn (advance d) rest) n v -> Run t r pc (f::rest) (1+n) v
| nested pc d rest len cap n m v w :
  t (targetAt pc d) = Some cap -> revised t r (targetAt pc d) len <= cap ->
  Run t r (targetAt pc d) (region (targetAt pc d) len) m v ->
  Run t r (pc+4) rest n w ->
  Run t r pc (Jump d::rest) (1+m+n) (v++w)
| resume pc f rest dst len n v :
  f <> Unchecked -> Run t r dst (region dst len) n v ->
  Run t r pc (f::rest) (1+n) (cut pc dst len::v).

Theorem amortized t r pc xs n v : Run t r pc xs n v ->
 n <= potential t r pc xs + total t r v.
Proof.
 intro H; induction H; rewrite potential_cons.
 - pose proof (positive_fee t pc f (raised t r (pc+4) rest) H). lia.
 - unfold potential in IHRun; destruct H as [->|[d ->]]; unfold fee; lia.
 - rewrite jump_potential in IHRun by assumption.
   destruct H as [->| ->]; unfold fee; [destruct (t (targetAt pc d))|]; lia.
 - rewrite total_app. unfold fee. rewrite H. unfold revised in H0.
   unfold potential in IHRun2. lia.
 - pose proof (positive_fee t pc f (raised t r (pc+4) rest) H).
   change (1+n <= N.max (r pc) (fee t pc f (raised t r (pc+4) rest)) +
            (toll r pc (revised t r dst len) + total t r v)).
   unfold revised,toll. lia.
Qed.

Definition test t r (row : Row3) :=
 let '(pc,(len,cost)) := row in (revised t r pc len =? cost).
Lemma row_price t r rows pc len b :
 forallb (test t r) rows = true -> In (pc,(len,b)) rows ->
 revised t r pc len = b.
Proof.
 intros A B. rewrite forallb_forall in A. specialize (A _ B).
 cbn [test] in A. apply N.eqb_eq;exact A.
Qed.
Lemma edge_price t r pc dst len b :
 revised t r dst len = b ->
 chargeEdge t r (cut pc dst len) = toll r pc b.
Proof. intros <-; reflexivity. Qed.
Print Assumptions amortized.
