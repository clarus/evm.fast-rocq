(** Cardinalities expressed arithmetically. Tables are used only as proof
    witnesses and are never materialized by the evaluator. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words.
From Candidate Require Import FiniteHost.
Open Scope N_scope.
Definition count {A} (l:list A) := N.of_nat (List.length l).
Definition size (A:Type) (n:N) := exists l:list A, covers l /\ count l=n.
Lemma mapped {A B} (f:A->B) l : count (map f l)=count l.
Proof. unfold count;rewrite length_map;reflexivity. Qed.
Lemma counted {A} (l:list A) : count l = N.of_nat (List.length l).
Proof. reflexivity. Qed.
Lemma cat {A} (l r:list A) : count (l++r)=count l+count r.
Proof. unfold count;rewrite length_app,Nat2N.inj_add;reflexivity. Qed.
Lemma same_length {A B} (f:A->list B) l n : (forall x,count (f x)=n) ->
 count (flat_map f l)=count l*n.
Proof.
 intros P. induction l as [|x l IH];[reflexivity|]. cbn [flat_map]. rewrite cat,P,IH.
 replace (count (x::l)) with (N.succ (count l)) by (unfold count;cbn [length];lia).
 rewrite N.mul_succ_l,N.add_comm;reflexivity.
Qed.
Lemma pair_size {A B} a b : size A a -> size B b -> size (A*B)%type (a*b).
Proof.
 intros (l&H&E) (r&G&F). exists (flat_map (fun x=>map (pair x) r) l).
 split.
 - intros [x y]. apply in_flat_map. exists x;split;[apply H|apply in_map,G].
 - rewrite (same_length _ _ b);[rewrite E;reflexivity|intros;rewrite mapped;exact F].
Qed.
Lemma word_size n : size (word n) (dimword n).
Proof.
 exists (map (fun i => (n2w (N.of_nat i):word n)) (seq 0 (N.to_nat (dimword n)))).
 split.
 - intro x. apply in_map_iff. exists (N.to_nat (w2n x)).
   split;[rewrite N2Nat.id;apply n2w_w2n|].
   apply in_seq. pose proof (w2n_lt x);lia.
 - rewrite mapped. unfold count;rewrite length_seq,N2Nat.id;reflexivity.
Qed.
Lemma option_size {A} n : size A n -> size (option A) (N.succ n).
Proof.
 intros (l&E&H). exists (None::map (@Some A) l). split;[apply option_complete,E|].
 unfold count in *;cbn [length];rewrite length_map;lia.
Qed.
Lemma table_card {A B} (eqA:forall x y:A,{x=y}+{x<>y}) (d:B) values keys :
 count (tables eqA d values keys)=count values^count keys.
Proof.
 induction keys as [|k ks IH];[change (count ([]:list A)) with 0;apply eq_sym,N.pow_0_r|].
 cbn [tables]. rewrite (same_length _ _ (count (tables eqA d values ks))).
 - rewrite IH. replace (count (k::ks)) with (N.succ (count ks)) by (unfold count;cbn [length];lia).
   rewrite N.pow_succ_r by lia. reflexivity.
 - intro v;apply mapped.
Qed.
Lemma fn_size {A B} (d:B) a b : size A a -> size B b -> size (A->B) (b^a).
Proof.
 intros (keys&H&<-)(values&G&<-).
 exists (tables (fun x y=>classical_dec (x=y)) d values keys). split.
 - exact (tables_complete _ _ _ _ G H).
 - apply table_card.
Qed.
