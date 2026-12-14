(** Algebra for the actual guest's bitwise udivmod loop. The condition on
    the divisor covers both 288 and 1000 in the G2 gas computation. *)
From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
Open Scope N_scope.

Definition DInv (a b i q r : N) :=
 i <= 64 /\ a < 2^64 /\ 0 < b <= 2^63 /\ r < b /\
 exists h, q = h*2^i /\ a / 2^i = h*b+r.
Definition digit (a j : N) := (a/2^j) mod 2.
Definition twice a j r := 2*r + digit a j.
Lemma start_div a b : a < 2^64 -> 0 < b <= 2^63 -> DInv a b 64 0 0.
Proof. intros A B. unfold DInv. rewrite N.div_small by lia. repeat split; try lia. exists 0;auto. Qed.
Lemma quotient_le a b i q r : DInv a b i q r -> q <= a.
Proof.
 intros (_&_&B&_&h&->&G).
 pose proof (N.div_mod a (2^i) ltac:(apply N.pow_nonzero;lia)) as D.
 assert (H : h <= a/2^i) by (rewrite G; nia).
 pose proof (N.mul_le_mono_l _ _ (2^i) H). rewrite (N.mul_comm h (2^i)). lia.
Qed.
Lemma finished a b q r :
 DInv a b 0 q r -> q = a/b /\ r = a mod b.
Proof.
 intros (_&_&B&R&h&Q&G). rewrite N.pow_0_r,N.mul_1_r in Q.
 rewrite N.pow_0_r,N.div_1_r in G. subst h.
 split; [apply N.div_unique with (r:=r)|apply N.mod_unique with (q:=q)]; nia.
Qed.
Lemma extract_bit a j :
 a/2^j = 2*(a/2^(N.succ j))+digit a j /\ digit a j < 2.
Proof.
 unfold digit. rewrite N.pow_succ_r' by lia. rewrite (N.mul_comm 2 (2^j)).
 rewrite <- N.Div0.div_div. split; [apply N.div_mod;lia|apply N.mod_lt;lia].
Qed.
Lemma next_div a b j q r :
 DInv a b (N.succ j) q r ->
 let v := twice a j r in v < 2^64 /\
 (if v <? b then DInv a b j q v else DInv a b j (q+2^j) (v-b)).
Proof.
 intros (J&A&B&R&h&Q&H). unfold twice. cbv zeta.
 destruct (extract_bit a j) as [E G]. rewrite N.pow_succ_r' in Q by lia.
 split; [lia|]. destruct (N.ltb_spec (2*r + digit a j) b).
 - unfold DInv. repeat split; try lia. exists (2*h); split; nia.
 - unfold DInv. repeat split; try lia. exists (2*h+1);split;nia.
Qed.
Lemma even_one h : N.lor (2*h) 1 = 2*h+1.
Proof. destruct h as [|[| |]];reflexivity. Qed.
Lemma set_digit h j : N.lor (h*2^(N.succ j)) (2^j) = h*2^(N.succ j)+2^j.
Proof.
 rewrite N.pow_succ_r' by lia.
 replace (h*(2*2^j)) with ((2*h)*2^j) by ring.
 replace (2^j) with (1*2^j) at 2 by ring.
 rewrite <- !N.shiftl_mul_pow2. rewrite <- N.shiftl_lor,even_one.
 rewrite !N.shiftl_mul_pow2. ring.
Qed.
Lemma last_bit a : N.land a 1 = a mod 2.
Proof. exact (N.land_ones a 1). Qed.
Lemma unword v : v < 2^64 -> w2n (n2w v : word 64) = v.
Proof. intro H. rewrite w2n_n2w. apply N.mod_small,H. Qed.
Lemma minus_exact x y : y <= x ->
 word_sub (n2w x : word 64) (n2w y) = n2w (x-y).
Proof.
 intros H. transitivity (word_sub (word_add (n2w (x-y)) (n2w y)) (n2w y) : word 64).
 - rewrite word_add_n2w. rewrite N.sub_add by assumption. reflexivity.
 - apply WORD_ADD_SUB.
Qed.
Lemma shift_exact v n : v < 2^64 -> n < 64 ->
 word_lsl (n2w v : word 64) n = n2w (v*2^n).
Proof.
 intros V B. unfold word_lsl. change (dimindex 64) with 64.
 rewrite (proj2 (N.ltb_ge (64-1) n)) by lia. rewrite unword by assumption. reflexivity.
Qed.
Lemma twice_exact a b j q r : DInv a b (N.succ j) q r ->
 word_or (word_lsl (n2w r : word 64) 1)
   (word_and (word_lsr (n2w a) j) (n2w 1)) = n2w (twice a j r).
Proof.
 intros (J&A&B&R&_). unfold twice. unfold word_and. rewrite w2n_lsr,unword by exact A.
 change (w2n (n2w 1 : word 64)) with 1. rewrite last_bit.
 change ((a/2^j) mod 2) with (digit a j).
 rewrite shift_exact by lia. unfold word_or. pose proof (proj2 (extract_bit a j)) as G.
 rewrite !unword by lia. replace (r*2^1) with (2*r) by lia.
 destruct (digit a j) as [|[| |]]; try lia; [rewrite N.lor_0_r,N.add_0_r|rewrite even_one]; reflexivity.
Qed.
Lemma quotient_exact a b j q r : DInv a b (N.succ j) q r ->
 word_or (n2w q : word 64) (word_lsl (n2w 1) j) = n2w (q+2^j).
Proof.
 intro H. pose proof (quotient_le _ _ _ _ _ H) as L.
 destruct H as (J&A&_&_&h&Q&_). rewrite shift_exact by lia. rewrite N.mul_1_l.
 unfold word_or. rewrite !unword by (lia || apply N.pow_lt_mono_r; lia).
 rewrite Q,set_digit. reflexivity.
Qed.
