From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import sptree.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.coretypes Require Import option.
From Galette.cakeml.compiler.backend Require Import word_depth wordLang.
From Stdlib Require Import Lia.
Open Scope N_scope.
From Galette.HOL.src.list.src Require Import list rich_list.
From Candidate Require Import Rank.
From Candidate Require Import RankLemma.
From Galette.HOL.src.finite_maps Require Import alist.
Definition Levels := list (N*N).
Definition grade (xs: Levels) n :=
 match lookup n (fromAList xs) with Some r => r | None => 0 end.
Definition Procedures := num_map (N * wordLang.prog 64).
Definition item (xs:Levels) (f:Procedures) (sizes:num_map N) cap n :=
 match lookup n f,lookup n sizes with
 | Some (_,p),Some w => descent (grade xs) n p && (w <=? cap)
 | _,_ => false end.
Definition ranked xs f sizes cap :=
 forallb (fun x => item xs f sizes cap (fst x)) xs.
Lemma positive xs f sizes cap : ranked xs f sizes cap = true ->
 forall n, 0 < grade xs n -> frame_ok sizes cap n /\
   exists ar p, lookup n f = Some (ar,p) /\ descent (grade xs) n p = true.
Proof.
 intros R n H. unfold grade in H. rewrite lookup_fromAList in H.
 destruct (ALOOKUP xs n) as [v|] eqn:E; [|lia].
 apply ALOOKUP_In in E.
 pose proof (proj1 (forallb_forall _ _) R _ E) as B.
 change (item xs f sizes cap n = true) in B.
 unfold item in B. destruct (lookup n f) as [[ar p]|] eqn:T;[|discriminate].
 destruct (lookup n sizes) as [w|] eqn:U;[|discriminate].
 apply Bool.andb_true_iff in B as [D M]. apply N.leb_le in M.
 split;[exists w;auto|exists ar,p;auto].
Qed.
Theorem full_bound xs f sizes cap n : ranked xs f sizes cap = true ->
 0 < grade xs n ->
 within sizes (space (grade xs) cap n) (full_call_graph n f).
Proof.
 intros R P. pose proof (positive _ _ _ _ R) as Good.
 destruct (Good _ P) as (S&ar&p&E&K).
 unfold full_call_graph. rewrite E. apply (branch_ok (grade xs)).
 - apply frame_ok_depth;assumption.
 - eapply graph_bound;[reflexivity|exact P|exact S| |exact K].
   intros d H. apply Good. unfold edge in H. apply Bool.andb_true_iff in H as [H _].
   apply N.ltb_lt,H.
Qed.
