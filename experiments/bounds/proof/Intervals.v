(** Price every suffix of a routine, including noncontiguous forward branches.
    Unknown transfers have no normal return rule. The domain is a well-bracketed
    path, not an assertion that the whole machine follows such a path. *)
From Galette Require Import Base.
From Candidate Require Import Flow.
Open Scope N_scope.

Definition External := N -> N -> Prop.
Definition Bounds := N -> option N.
Definition dominates (calls : External) (t : Bounds) :=
 forall dst n, calls dst n -> exists b, t dst = Some b /\ n <= b.
Definition targetAt pc d := (pc+d) mod (2^64).
Definition direct (d : N) := (4 <=? d) && (d <? 2^63) && (d mod 4 =? 0).
Definition advance d := N.to_nat (d/4-1).

Inductive Returns (calls : External) : N -> list flow -> N -> Prop :=
| done pc rest : Returns calls pc (Indirect::rest) 1
| next pc f rest n : (f = Next \/ exists d, f = Test d) ->
    Returns calls (pc+4) rest n -> Returns calls pc (f::rest) (1+n)
| forward pc f rest n d : (f = Jump d \/ f = Test d) -> direct d = true ->
    Returns calls (pc+d) (skipn (advance d) rest) n ->
    Returns calls pc (f::rest) (1+n)
| invoke pc d rest n m : calls (targetAt pc d) m ->
    Returns calls (pc+4) rest n -> Returns calls pc (Jump d::rest) (1+m+n).

Definition forwardCost d (l : list N) :=
 if direct d then nth (advance d) l 0 else 0.
Definition fee (t : Bounds) pc f (l : list N) :=
 let tail := hd 0 l in
 match f with
 | Next => 1+tail
 | Test d => 1+N.max tail (forwardCost d l)
 | Jump d =>
   match t (targetAt pc d) with
   | Some c => 1+N.max (c+tail) (forwardCost d l)
   | None => 1+forwardCost d l
   end
 | Indirect => 1
 | Unchecked => 0
 end.
Fixpoint prices (t : Bounds) (pc : N) (xs : list flow) : list N :=
 match xs with [] => [] | f::rest =>
 let l := prices t (pc+4) rest in fee t pc f l :: l
 end.
Definition upper t pc xs := hd 0 (prices t pc xs).
Lemma price_cons t pc f xs :
 upper t pc (f::xs) = fee t pc f (prices t (pc+4) xs).
Proof. reflexivity. Qed.
Lemma price_skip t n pc xs :
 upper t (pc+4*N.of_nat n) (skipn n xs) = nth n (prices t pc xs) 0.
Proof.
 revert pc xs; induction n as [|n IH]; intros pc xs.
 - replace (pc+4*N.of_nat 0) with pc by lia. destruct xs; reflexivity.
 - destruct xs as [|x xs]; [reflexivity|].
   replace (pc+4*N.of_nat (S n)) with (pc+4+4*N.of_nat n) by lia.
   exact (IH (pc+4) xs).
Qed.
Lemma jump_cost t pc d rest : direct d = true ->
 upper t (pc+d) (skipn (advance d) rest) =
 forwardCost d (prices t (pc+4) rest).
Proof.
 intro H; unfold forwardCost; rewrite H.
 rewrite <- price_skip; f_equal. unfold direct in H.
 apply Bool.andb_true_iff in H as [G E]. apply Bool.andb_true_iff in G as [G _].
 apply N.leb_le in G. apply N.eqb_eq in E.
 unfold advance; rewrite N2Nat.id. pose proof (N.div_mod d 4 ltac:(lia)); lia.
Qed.
Theorem returns_bound calls t : dominates calls t ->
 forall pc xs n, Returns calls pc xs n -> n <= upper t pc xs.
Proof.
 intros D pc xs n H. induction H; rewrite price_cons.
 - apply N.le_refl.
 - unfold upper in IHReturns; destruct H as [->|[d ->]]; unfold fee; lia.
 - rewrite jump_cost in IHReturns by assumption.
   destruct H as [->| ->]; unfold fee; [destruct (t (targetAt pc d))|]; lia.
 - destruct (D _ _ H) as (b&E&G).
   unfold upper in IHReturns. unfold fee. rewrite E. lia.
Qed.
Definition noChild : External := fun _ _ => False.
Definition empty : Bounds := fun _ => None.
Lemma empty_sound : dominates noChild empty.
Proof. intros dst n H; contradiction. Qed.
Print Assumptions returns_bound.
