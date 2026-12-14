(** Finite visibility without a length restriction on the list-valued input. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words.
From InitE.Guest Require Import HostMemory.
Open Scope N_scope.
Definition covers {A:Type} (l:list A) := forall x, In x l.
Lemma words_complete n : exists l, @covers (word n) l.
Proof.
 exists (map (fun i => (n2w (N.of_nat i):word n)) (seq 0 (N.to_nat (dimword n)))).
 intro x. apply in_map_iff. exists (N.to_nat (w2n x)).
 split;[rewrite N2Nat.id;apply n2w_w2n|].
 apply in_seq. pose proof (w2n_lt x);lia.
Qed.
Lemma option_complete {A} (l:list A) : covers l -> covers (None::map (@Some A) l).
Proof. intros H [x|];[right;apply in_map,H|left;reflexivity]. Qed.
Section Maps.
Context {A B:Type} (eqA : forall x y:A,{x=y}+{x<>y}) (d:B) (values:list B).
Definition put (k:A) (v:B) (f:A->B) (j:A) := if eqA j k then v else f j.
Fixpoint tables (keys:list A) : list (A -> B) :=
 match keys with
 | [] => [fun _=>d]
 | k::ks => flat_map (fun v => map (put k v) (tables ks)) values
 end.
Lemma tables_cover keys f : covers values ->
 exists g, In g (tables keys) /\ forall x, In x keys -> g x = f x.
Proof.
 intros P. induction keys as [|k ks [g [Q E]]].
 - exists (fun _=>d);split;[left;reflexivity|intros x H;contradiction].
 - exists (put k (f k) g). split.
   + apply in_flat_map. exists (f k);split;[apply P|apply in_map,Q].
   + intros x H;unfold put. destruct (eqA x k);[congruence|apply E;destruct H;congruence].
Qed.
Lemma tables_complete keys : covers values -> covers keys -> covers (tables keys).
Proof.
 intros P Q f. destruct (tables_cover keys f P) as (g&L&H).
 replace f with g;[exact L|apply functional_extensionality;intro;apply H,Q].
Qed.
End Maps.
Lemma address_eq (x y:word 64) : {x=y}+{x<>y}.
Proof. destruct (N.eq_dec (w2n x) (w2n y)) as [E|E].
 - left;rewrite <- (n2w_w2n x),<- (n2w_w2n y),E;reflexivity.
 - right;congruence.
Defined.
Theorem finite_host : exists l, @covers HostMemory l.
Proof.
 destruct (words_complete 8) as (vs&V). destruct (words_complete 64) as (ks&K).
 exists (tables address_eq None (None::map (@Some (word 8)) vs) ks).
 apply tables_complete;[exact (option_complete _ V)|exact K].
Qed.
