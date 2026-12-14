(** Stack space from a finite rank, using the branch identity from InitE.Compilation.FastMaximum. *)
From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import sptree.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.coretypes Require Import option.
From Galette.cakeml.compiler.backend Require Import word_depth wordLang.
From Stdlib Require Import Lia.
Open Scope N_scope.

Lemma max_depth_mk_Branch ss t1 t2 :
  max_depth ss (mk_Branch t1 t2) =
  OPTION_MAP2 MAX (max_depth ss t1) (max_depth ss t2).
Proof.
  unfold mk_Branch.
  destruct (decide (t1 = t2)) as [E|E].
  - subst t2. destruct (max_depth ss t1) as [d|] eqn:H;
      cbn [OPTION_MAP2 IS_SOME THE]; try reflexivity.
    unfold OPTION_MAP2; cbn; rewrite MAX_max, N.max_id; reflexivity.
  - destruct (decide (t1 = Leaf)) as [H1|H1].
    + subst t1. destruct (max_depth ss t2) as [d|] eqn:H;
        cbn [max_depth OPTION_MAP2 IS_SOME THE]; try reflexivity.
      unfold OPTION_MAP2; cbn; rewrite MAX_max, N.max_0_l; reflexivity.
    + destruct (decide (t2 = Leaf)) as [H2|H2].
      * subst t2. destruct (max_depth ss t1) as [d|] eqn:H;
          cbn [max_depth OPTION_MAP2 IS_SOME THE]; try reflexivity.
        unfold OPTION_MAP2; cbn; rewrite MAX_max, N.max_0_r; reflexivity.
      * destruct (decide (t1 = Unknown)) as [Hu|Hu].
        -- subst t1. destruct (max_depth ss t2);
             reflexivity.
        -- destruct (decide (t2 = Unknown)) as [Hu2|Hu2].
           ++ subst t2. destruct (max_depth ss t1); reflexivity.
           ++ reflexivity.
Qed.

From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.pred_set.src Require Import pred_set.
Section Rank.
Variable level : N -> N.
Definition edge n d := (0 <? level d) && (level d <? level n).
Fixpoint descent (n : N) (p : wordLang.prog 64) : bool :=
 match p with
 | wordLang.Seq x y | wordLang.If _ _ _ x y => descent n x && descent n y
 | wordLang.Loop _ x _ | wordLang.MustTerminate x => descent n x
 | wordLang.Install _ _ _ _ _ | wordLang.Call _ None _ _ => false
 | wordLang.Call r (Some d) _ h => edge n d &&
   ((match r with Some (_,(_, (x,_))) => descent n x | _ => true end) &&
    (match h with Some (_, (x,_)) => descent n x | _ => true end))
 | _ => true end.
Variable sizes:num_map N.
Variable limit:N.
Definition space n := level n * (limit+3).
Definition frame_ok n := exists v, lookup n sizes = Some v /\ v <= limit.
Definition within b t := exists d, max_depth sizes t = Some d /\ d <= b.
Lemma wider b b' t : b <= b' -> within b t -> within b' t.
Proof. intros L (z&E&H); exists z;split;auto;lia. Qed.
Lemma leaf_ok b : within b Leaf.
Proof. exists 0;split;[reflexivity|lia]. Qed.
Lemma branch_ok b t u : within b t -> within b u -> within b (Branch t u).
Proof.
 intros (x&A&B) (y&C&D). exists (MAX x y). split; [cbn [max_depth];rewrite A,C;reflexivity|].
 rewrite MAX_max;lia.
Qed.
Lemma join_ok b t u : within b t -> within b u -> within b (mk_Branch t u).
Proof.
 intros T U. destruct (branch_ok _ _ _ T U) as (d&E&H).
 exists d. split;[rewrite max_depth_mk_Branch;exact E|exact H].
Qed.
Lemma frame_ok_depth n : 0 < level n -> frame_ok n -> within (space n) (word_depth.Call n Leaf).
Proof.
 intros A (v&B&C). exists (v+0). split;[cbn [max_depth]; rewrite B;reflexivity|unfold space;nia].
Qed.
Lemma grow n d t : level d < level n -> frame_ok n -> within (space d) t ->
 within (space n) (word_depth.Call n t) /\ within (space n) (word_depth.Call n (word_depth.Const 3 t)).
Proof.
 intros K (v&B&C) (z&E&H).
 split;[exists (v+z)|exists (v+(3+z))];split;
 try (cbn [max_depth]; rewrite B,E;reflexivity);unfold space in *;nia.
Qed.
Definition available (funs:num_map (N * wordLang.prog 64)) n :=
 forall d, edge n d = true -> frame_ok d /\
   exists ar p, lookup d funs = Some (ar,p) /\ descent d p = true.
Lemma decrease f n d : available f n -> edge n d = true ->
 available f d /\ available (delete d f) d.
Proof.
 intros A D. unfold edge in D. apply Bool.andb_true_iff in D as [_ D]. apply N.ltb_lt in D.
 split; intros k K; unfold edge in K; apply Bool.andb_true_iff in K as [B C];apply N.ltb_lt in C;
 destruct (A k ltac:(unfold edge;apply Bool.andb_true_iff;split;[exact B|apply N.ltb_lt;lia])) as (F&ar&p&E&G);
 (split;[exact F|exists ar,p;split;[|exact G]]; try exact E).
 rewrite lookup_delete;destruct (decide (k=d)) as [Keq|];[subst k;lia|exact E].
Qed.
End Rank.
