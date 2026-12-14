From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import sptree.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.coretypes Require Import option.
From Galette.cakeml.compiler.backend Require Import word_depth wordLang.
From Stdlib Require Import Lia.
Open Scope N_scope.
From Galette.HOL.src.list.src Require Import list rich_list.
From Candidate Require Import Rank.
Section Graph.
Context (lev : N -> N) (ss : num_map N) (lim : N).
Local Abbreviation sized := (frame_ok ss lim).
Local Abbreviation budget := (space lev lim).
Local Abbreviation ok := (within ss).
Local Abbreviation avail := (available lev ss lim).
Theorem graph_bound h :
 forall n, lev n = h -> 0 < lev n -> sized n ->
 forall f, avail f n ->
 forall p ns total, descent lev n p = true ->
 ok (budget n) (call_graph f n ns total p).
Proof.
 induction h as [h IHh] using (well_founded_induction N.lt_wf_0).
 intros n En Pos Size f A. subst h.
 destruct (@call_graph_eqns 64) as (SeqC & IfC & CallC & MtC & AlC & InC & LoopC & Other).
 fix Sub 1. intros p ns total C.
 destruct p; cbn [descent] in C;try discriminate;
   try (rewrite Other; apply (leaf_ok lev));
   try (rewrite AlC; exact (frame_ok_depth lev ss lim _ Pos Size));
   try (rewrite MtC; apply Sub;exact C);
   try (rewrite LoopC; apply Sub;exact C);
   try (first [rewrite SeqC|rewrite IfC];apply Bool.andb_true_iff in C as [X Y];
      apply (join_ok lev); apply Sub;assumption).
 all: try (match goal with |- context[call_graph _ _ _ _ ?x] =>
     rewrite (Other f n ns total x);apply (leaf_ok lev) end).
 rewrite CallC. destruct o0 as [d|]; [|discriminate].
 apply Bool.andb_true_iff in C as [Ed B]. apply Bool.andb_true_iff in B as [Rt Hand].
 destruct (A _ Ed) as (Fd&ar&b&L&Good).
 destruct (decrease _ _ _ _ _ _ A Ed) as [Af Ad].
 unfold edge in Ed. apply Bool.andb_true_iff in Ed as [P Q]. apply N.ltb_lt in P,Q.
 assert (First : ok (budget d) (word_depth.Call d Leaf)) by (apply frame_ok_depth;assumption).
 pose proof (grow _ _ _ _ _ _ Q Size First) as [F1 F2].
 destruct (MEM d ns && match o with None => true | Some _ => false end);[apply (leaf_ok lev)|].
 rewrite L. destruct o as [[vs [live [ret [x y]]]]|].
 - pose proof (IHh (lev d) Q d eq_refl P Fd _ Ad b [d] total Good) as D.
   pose proof (grow _ _ _ _ _ _ Q Size D) as [R1 R2].
   destruct o1 as [[v [q [l1 l2]]]|].
   + apply (branch_ok lev);[exact F2|]. apply (join_ok lev);[exact R2|].
     apply (join_ok lev);apply Sub;assumption.
   + apply (branch_ok lev);[exact F1|]. apply (join_ok lev);[exact R1|].
     apply Sub;assumption.
 - destruct (LENGTH ns <? total); [|apply (leaf_ok lev)].
   assert (W : budget d <= budget n) by (unfold space; apply N.mul_le_mono_r;lia).
   apply (join_ok lev).
   + eapply (wider lev);[exact W|exact First].
   + eapply (wider lev);[exact W|exact (IHh (lev d) Q d eq_refl P Fd _ Af b (d::ns) total Good)].
Qed.
End Graph.
