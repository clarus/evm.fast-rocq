(** Finitary reduction of the input lists. Length appears on the bus modulo
    2^64. The challenge gas reader also observes offsets beyond the bus. *)
From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src Require Import list rich_list.
From InitE.Guest Require Import GasLimit ByteCodec HostMemory.
From InitE.InitE Require Import Parameters.
Open Scope N_scope.
Definition reach := 8589935012.
Definition shortest_length n := if n <? reach then n else reach+(n-reach) mod (2^64).
Lemma representation n :
 shortest_length n <= n /\ shortest_length n < reach+2^64 /\
 (n2w (shortest_length n):word 64)=n2w n /\
 (n<reach /\ shortest_length n=n \/ reach<=shortest_length n).
Proof.
 unfold shortest_length. destruct (N.ltb_spec n reach) as [L|L].
 - intuition lia.
 - assert (P:(n-reach) mod (2^64) <= n-reach) by (apply N.mod_le;discriminate).
   pose proof (N.mod_lt (n-reach) (2^64) ltac:(discriminate)).
   split;[lia|]. split;[lia|]. split;[|right;lia].
   rewrite <- word_add_n2w.
   change (n2w ((n-reach) mod 2^64):word 64) with (n2w (w2n (n2w (n-reach):word 64)):word 64).
   rewrite n2w_w2n,word_add_n2w. f_equal;lia.
Qed.
Lemma skip_tail {X} (p a b:list X) i d :
 i < LENGTH p -> nthN i (p++a) d=nthN i (p++b) d.
Proof.
 revert i. induction p as [|x p IH];intros i H;cbn [LENGTH] in H;[lia|].
 cbn [app nthN]. destruct (N.eqb_spec i 0);[reflexivity|]. apply IH;lia.
Qed.
Lemma limited x n : le32 x n < 4294967296.
Proof.
 unfold le32,GasLimit.byte.
 pose proof (w2n_lt (nthN n x (n2w 0))).
 pose proof (w2n_lt (nthN (n+1) x (n2w 0))).
 pose proof (w2n_lt (nthN (n+2) x (n2w 0))).
 pose proof (w2n_lt (nthN (n+3) x (n2w 0))).
 change (dimword 8) with 256 in *. lia.
Qed.
Lemma le32_prefix (p a b:InputBlob) n : n+3<LENGTH p -> le32 (p++a) n=le32 (p++b) n.
Proof. unfold le32,GasLimit.byte; intro H;repeat rewrite (skip_tail p a b) by lia;reflexivity. Qed.
Lemma same_limit (p a b:InputBlob) : reach<=LENGTH p ->
 declaredGasLimit (p++a)=declaredGasLimit (p++b).
Proof.
 unfold reach,declaredGasLimit,le64. intros L. cbv zeta.
 pose proof (limited (p++b) 2).
 rewrite (le32_prefix p a b 2) by lia.
 pose proof (limited (p++b) (2+le32 (p++b) 2)).
 rewrite (le32_prefix p a b (2+le32 (p++b) 2)) by lia.
 rewrite !le32_prefix with (a:=a) (b:=b) by lia;reflexivity.
Qed.
