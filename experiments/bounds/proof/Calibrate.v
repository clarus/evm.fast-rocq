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
Lemma same_host (p a b:InputBlob) : reach<=LENGTH p ->
 (n2w (LENGTH (p++a)) : word 64)=n2w (LENGTH (p++b)) ->
 guestHostMemory (p++a)=guestHostMemory (p++b).
Proof.
 intros P L. apply functional_extensionality;intro u.
 unfold guestHostMemory. cbv zeta.
 destruct ((inputStart <=? w2n u) && (w2n u <? inputEnd)) eqn:H;[|reflexivity].
 apply Bool.andb_true_iff in H as [U V]. apply N.leb_le in U. apply N.ltb_lt in V.
 apply (f_equal (@Some word8)). unfold hostInputBytes. rewrite L. rewrite !app_assoc. rewrite <- (app_assoc _ a _), <- (app_assoc _ b _).
 apply skip_tail. rewrite !LENGTH_length,!length_app. rewrite LENGTH_length in P. unfold reach in P. unfold inputEnd,inputSize in V;lia.
Qed.
Definition bound := reach+2^64.
Theorem compress i : exists j, LENGTH j<bound /\ declaredGasLimit j=declaredGasLimit i /\
 guestHostMemory j=guestHostMemory i.
Proof.
 destruct (representation (LENGTH i)) as (A&B&C&[[L X]|L]).
 - exists i. rewrite X in B. unfold bound;auto.
 - set (k:=shortest_length (LENGTH i)) in *.
   set (p:=firstn (N.to_nat k) i). set (r:=skipn (N.to_nat k) i).
   assert (I:p++r=i) by apply firstn_skipn.
   assert (P:LENGTH p=k).
   { unfold p;rewrite LENGTH_length,firstn_length. rewrite LENGTH_length in A. lia. }
   exists p. split;[unfold bound;lia|].
   assert (G:declaredGasLimit (p++[])=declaredGasLimit (p++r)) by (apply same_limit;lia).
   assert (H:guestHostMemory (p++[])=guestHostMemory (p++r)).
   { apply same_host;[lia|]. rewrite app_nil_r,I,P. exact C. }
   rewrite app_nil_r,I in G,H;auto.
Qed.
