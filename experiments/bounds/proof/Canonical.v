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
From Candidate Require Import PrefixGas.
Definition visible := 134217712.
Lemma same_record (p a b:InputBlob) : visible<=LENGTH p ->
 (n2w (LENGTH (p++a)) : word 64)=n2w (LENGTH (p++b)) ->
 guestHostMemory (p++a)=guestHostMemory (p++b).
Proof.
 intros P L. apply functional_extensionality;intro u.
 unfold guestHostMemory. cbv zeta.
 destruct ((inputStart <=? w2n u) && (w2n u <? inputEnd)) eqn:H;[|reflexivity].
 rewrite Bool.andb_true_iff,N.leb_le,N.ltb_lt in H.
 apply (f_equal (@Some word8)). unfold hostInputBytes. rewrite L. rewrite !app_assoc.
 rewrite <- (app_assoc _ a _), <- (app_assoc _ b _).
 apply skip_tail.
 assert (len:forall a b:InputBlob,LENGTH (a++b)=LENGTH a+LENGTH b)
 by (intros;rewrite !LENGTH_length,length_app,Nat2N.inj_add;reflexivity).
 rewrite !len,LENGTH_REPLICATE.
 change (w2n u-inputStart<8+8+LENGTH p).
 unfold inputEnd,inputSize in H. unfold visible in P. lia.
Qed.
Definition form (x:InputBlob) :=
 LENGTH x<visible \/ exists p n, LENGTH p=visible /\ n<2^64 /\ x=p++zeros n.
Lemma len_app (a b:InputBlob) : LENGTH (a++b)=LENGTH a+LENGTH b.
Proof. rewrite !LENGTH_length,length_app,Nat2N.inj_add;reflexivity. Qed.
Lemma shorter x : form x -> LENGTH x < visible+2^64.
Proof.
 intros [L|(p&n&L&N&->)];[lia|]. unfold zeros. rewrite len_app,LENGTH_REPLICATE;lia.
Qed.
Lemma shorten p a : LENGTH p=visible ->
 exists j, form j /\ declaredGasLimit j <= declaredGasLimit (p++a) /\
 guestHostMemory j=guestHostMemory (p++a).
Proof.
 intros L. exists (p++zeros (LENGTH a mod 2^64)).
 split;[right;exists p,(LENGTH a mod 2^64);split;[exact L|split;[apply N.mod_lt;discriminate|reflexivity]]|].
 split;[rewrite padded_limit;apply monotone|].
 apply same_record;[lia|]. unfold zeros. rewrite !len_app,LENGTH_REPLICATE,<- !word_add_n2w.
 change (n2w (LENGTH a mod 2^64):word 64) with (n2w (w2n (n2w (LENGTH a):word 64)):word 64).
 rewrite n2w_w2n;reflexivity.
Qed.
Theorem representative i : exists j, form j /\ declaredGasLimit j<=declaredGasLimit i /\
 guestHostMemory j=guestHostMemory i.
Proof.
 destruct (N.lt_ge_cases (LENGTH i) visible) as [L|L].
 - exists i. split;[left;exact L|split;reflexivity].
 - generalize (eq_refl visible). generalize visible at 1. intros k E.
   assert (P:LENGTH (firstn (N.to_nat k) i)=visible).
   { rewrite LENGTH_length,firstn_length. rewrite LENGTH_length in L. lia. }
   destruct (shorten _ (skipn (N.to_nat k) i) P) as (j&H). rewrite firstn_skipn in H. eauto.
Qed.
