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
From Candidate Require Import PrefixGas Canonical.
Lemma read_zero i n : nthN i (zeros n) (n2w 0)=n2w 0.
Proof.
 unfold zeros. revert i. induction n using N.peano_ind;intro i;[reflexivity|].
 rewrite (proj2 (REPLICATE_thm n _)). cbn [nthN].
 destruct (i=?0);[reflexivity|apply IHn].
Qed.
Lemma known_prefix p x y :
 (forall i,nthN i x (n2w 0:word 8)=nthN i y (n2w 0)) ->
 forall i,nthN i (p++x) (n2w 0)=nthN i (p++y) (n2w 0).
Proof.
 intros H. induction p as [|w p IH];intro i;[apply H|].
 cbn [app nthN]. destruct (i=?0);[reflexivity|apply IH].
Qed.
Lemma zero_ext x n i : nthN i (x++zeros n) (n2w 0)=nthN i x (n2w 0).
Proof.
 replace (nthN i x (n2w 0)) with (nthN i (x++[]) (n2w 0)) by (rewrite app_nil_r;reflexivity).
 apply known_prefix. intros;apply read_zero.
Qed.
Lemma host_padding p n :
 (n2w (LENGTH (p++zeros n)) : word 64)=n2w (LENGTH p) ->
 guestHostMemory (p++zeros n)=guestHostMemory p.
Proof.
 intros L. apply functional_extensionality;intro u.
 unfold guestHostMemory;cbv zeta.
 destruct ((inputStart <=? w2n u) && (w2n u <? inputEnd));[|reflexivity].
 apply (f_equal (@Some word8)). unfold hostInputBytes. rewrite L.
 apply known_prefix. intro i. apply known_prefix. intro j.
 change (nthN j ((p++zeros n)++zeros ((8-LENGTH (p++zeros n) mod 8) mod 8)) (n2w 0)=nthN j (p++zeros ((8-LENGTH p mod 8) mod 8)) (n2w 0)).
 rewrite !zero_ext;reflexivity.
Qed.
Lemma more_zeros m n : zeros (m+n)=zeros m++zeros n.
Proof.
 unfold zeros. induction m using N.peano_ind;[reflexivity|].
 rewrite N.add_succ_l, (proj2 (REPLICATE_thm _ _)),(proj2 (REPLICATE_thm m _)),IHm;reflexivity.
Qed.
Definition full j := exists p n, LENGTH p=visible /\ n<2^64 /\ j=p++zeros n.
Lemma encode_short x : LENGTH x<visible ->
 exists j, full j /\ declaredGasLimit j=declaredGasLimit x /\ guestHostMemory j=guestHostMemory x.
Proof.
 intro A. set (m:=visible-LENGTH x). set (n:=2^64-m).
 assert (B:m+n=2^64 /\ n<2^64) by (unfold n,m,visible in *;lia).
 exists (x++zeros (2^64)). split.
 - exists (x++zeros m),n. split.
   + rewrite len_app. unfold zeros. rewrite LENGTH_REPLICATE. unfold m;lia.
   + split;[lia|]. rewrite <- app_assoc,<-more_zeros,(proj1 B). reflexivity.
 - split;[apply padded_limit|]. apply host_padding. rewrite len_app.
   unfold zeros. rewrite LENGTH_REPLICATE,<-word_add_n2w.
   change (n2w (2^64):word 64) with (n2w 0:word 64). apply (proj1 WORD_ADD_0).
Qed.
Theorem full_rep i : exists j, full j /\ declaredGasLimit j<=declaredGasLimit i /\
 guestHostMemory j=guestHostMemory i.
Proof.
 destruct (representative i) as (j&[L|L]&G&H).
 - destruct (encode_short j L) as (x&P&A&B). exists x. split;[exact P|]. split;[lia|congruence].
 - exists j;auto.
Qed.
