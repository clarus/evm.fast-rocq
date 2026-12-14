From Galette Require Import Base Classical.
From Candidate Require Import FunSize.
Open Scope N_scope.
Section Ranking.
Context {A:Type} (D:A->N->Prop).
Hypothesis functional : forall x n m,D x n -> D x m -> n=m.
Hypothesis predecessor : forall x n,D x (N.succ n) -> 0<n -> exists y,D y n.
Definition label (x:A) := N.to_nat (select (D x)).
Lemma index_of x n : D x n -> label x=N.to_nat n.
Proof.
 intros P. unfold label. f_equal. eapply functional;[apply select_spec;exists n;exact P|exact P].
Qed.
Lemma no_gaps n : (exists x,D x n) ->
 forall k,0<k -> k<=n -> exists y,D y k.
Proof.
 induction n using N.peano_ind;intros (x&X) k G L;[lia|].
 destruct (N.eq_dec k (N.succ n)) as [E|E];[subst;eauto|].
 apply IHn;[exact (predecessor x n X ltac:(lia))|assumption|lia].
Qed.
Theorem length_price l x n :
 (forall y k,D y k -> In y l) -> D x n -> n<=count l.
Proof.
 intros C X.
 assert (I:incl (seq 1 (N.to_nat n)) (map label l)).
 { intros i H. apply in_seq in H.
   destruct (no_gaps n (ex_intro _ x X) (N.of_nat i) ltac:(lia) ltac:(lia)) as (y&Y).
   apply in_map_iff. exists y. split;[rewrite (index_of _ _ Y),Nat2N.id;reflexivity|exact (C _ _ Y)]. }
 pose proof (NoDup_incl_length (seq_NoDup _ _) I) as L.
 rewrite length_seq,length_map in L. unfold count;lia.
Qed.
End Ranking.
