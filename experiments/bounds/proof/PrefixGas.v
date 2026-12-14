(** Finitary reduction of the input lists. Length appears on the bus modulo
    2^64. The challenge gas reader also observes offsets beyond the bus. *)
From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src Require Import list rich_list.
From InitE.Guest Require Import GasLimit ByteCodec HostMemory.
From InitE.InitE Require Import Parameters.
Open Scope N_scope.
From Candidate Require Import Splitting.
Lemma nil_byte (p:InputBlob) i : LENGTH p <= i -> GasLimit.byte p i=0.
Proof.
 intros L. unfold GasLimit.byte. rewrite nthN_eq_nth,nth_overflow;[reflexivity|].
 rewrite LENGTH_length in L. lia.
Qed.
Lemma after_end p i : LENGTH p<=i -> le32 p i=0.
Proof. unfold le32;intros L. repeat rewrite nil_byte by lia;reflexivity. Qed.
Lemma byte_grows p a i : GasLimit.byte p i <= GasLimit.byte (p++a) i.
Proof.
 destruct (N.lt_ge_cases i (LENGTH p)) as [H|H].
 - unfold GasLimit.byte. rewrite (skip_tail p a [] _ _ H),app_nil_r;reflexivity.
 - rewrite nil_byte by assumption;lia.
Qed.
Lemma value_grows p a i : le32 p i <= le32 (p++a) i.
Proof.
 unfold le32. repeat apply N.add_le_mono;try apply byte_grows;
 apply N.mul_le_mono_r,byte_grows.
Qed.
Theorem monotone p a : declaredGasLimit p <= declaredGasLimit (p++a).
Proof.
 unfold declaredGasLimit,le64. cbv zeta.
 destruct (N.lt_ge_cases (2+3) (LENGTH p)) as [U|U].
 2: { repeat rewrite (after_end p) by lia;lia. }
 rewrite (le32_prefix p a [] _ U),app_nil_r.
 destruct (N.lt_ge_cases (2+le32 p 2+3) (LENGTH p)) as [V|V].
 2: { rewrite (after_end p (2+le32 p 2+le32 p (2+le32 p 2)+412)) by lia.
      rewrite (after_end p (2+le32 p 2+le32 p (2+le32 p 2)+412+4)) by lia;lia. }
 rewrite (le32_prefix p a [] _ V),app_nil_r.
 apply N.add_le_mono;[apply value_grows|apply N.mul_le_mono_r,value_grows].
Qed.
Definition zeros n := REPLICATE n (n2w 0:word 8).
Lemma zeros_read i n : GasLimit.byte (zeros n) i=0.
Proof.
 unfold zeros,GasLimit.byte. revert i. induction n using N.peano_ind;intro i;[reflexivity|].
 rewrite (proj2 (REPLICATE_thm n _)). cbn [nthN].
 destruct (i=?0);[reflexivity|apply IHn].
Qed.
Lemma neutral p n i : GasLimit.byte (p++zeros n) i=GasLimit.byte p i.
Proof.
 revert i. induction p as [|x p IH];intro i;[apply zeros_read|].
 unfold GasLimit.byte in *. cbn [app nthN]. destruct (i=?0);[reflexivity|apply IH].
Qed.
Lemma padded_limit p n : declaredGasLimit (p++zeros n)=declaredGasLimit p.
Proof.
 assert (T:forall i,le32 (p++zeros n) i=le32 p i).
 { intro i. unfold le32;rewrite !neutral;reflexivity. }
 unfold declaredGasLimit,le64;cbv zeta. rewrite !T;reflexivity.
Qed.
