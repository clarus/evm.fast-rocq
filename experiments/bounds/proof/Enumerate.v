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
From Candidate Require Import PrefixGas Canonical CappedInputs FiniteHost FunSize.
Lemma exact_bytes n : exists l:list InputBlob, count l=256^n /\
 forall x:InputBlob, LENGTH x=n -> In x l.
Proof.
 induction n using N.peano_ind.
 - exists [[]]. split;[reflexivity|]. intros [|x xs] H;[left;reflexivity|cbn [LENGTH] in H;lia].
 - destruct IHn as (l&H&E). destruct (word_size 8) as (vs&V&D).
   exists (flat_map (fun v=>List.map (cons v) l) vs).
   split.
   + rewrite (same_length _ _ (count l));[|intro x;apply mapped].
     rewrite D,H,N.pow_succ_r by lia. reflexivity.
   + intros [|x xs] T;cbn [LENGTH] in T;[lia|].
     apply in_flat_map. exists x;split;[apply V|apply in_map,E;lia].
Qed.
Definition gridSize := 2^1073741760.
Local Opaque gridSize.
Lemma quantity : 256^visible*2^64=gridSize.
Proof.
 change (256^visible*2^64) with ((2^8)^visible*2^64).
 rewrite <- N.pow_mul_r,<- N.pow_add_r;reflexivity.
Qed.
Theorem finite_cases :
 exists l:list InputBlob, count l=gridSize /\
 (forall x,In x l -> full x) /\
 (forall x,full x -> In x l).
Proof.
 destruct (exact_bytes visible) as (ps&P&C).
 destruct (word_size 64) as (ws&W&L).
 set (raw:=flat_map (fun p=> List.map (fun w=>p++zeros (w2n w)) ws) ps).
 assert (K:count raw=gridSize).
 { unfold raw. rewrite (same_length _ _ (count ws));[|intro x;apply mapped].
   change (count ps*count ws=gridSize). rewrite P,L. exact quantity. }
 (* All lists of this length and all word values are covered. *)
 assert (E:forall x,full x -> In x raw).
 { intros x (p&n&H&B&->). apply in_flat_map. exists p. split;[auto|].
   apply in_map_iff. exists (n2w n:word 64).
   split;[rewrite w2n_n2w,N.mod_small by exact B;reflexivity|apply W]. }
 set (fixup:=fun x=>if classical_dec (full x) then x else zeros visible).
 exists (List.map fixup raw). split;[rewrite mapped;exact K|]. split.
 - intros x H. apply in_map_iff in H as (u&<-&_). unfold fixup.
   destruct (classical_dec (full u));[assumption|].
   exists (zeros visible),0. split;[apply LENGTH_REPLICATE|].
   split;[reflexivity|]. change (zeros 0) with ([]:InputBlob);rewrite app_nil_r;reflexivity.
 - intros x H. apply in_map_iff. exists x;split;[unfold fixup;destruct (classical_dec (full x));tauto|auto].
Qed.
