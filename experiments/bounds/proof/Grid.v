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
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.pancake.semantics Require panSem.
From InitE.Guest Require Import Ast.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import PrefixGas Canonical CappedInputs Uniform Tight.
(** No large zero extension in this definition. The size tag w ranges over
    all words independently of the visible payload, even on short inputs. *)
Definition bus (p:InputBlob) (w:word 64) : HostMemory :=
 let bytes := zeros 8 ++ leBytes w ++ p in
 fun u =>
 if (inputStart <=? w2n u) && (w2n u <? inputEnd)
 then Some (nthN (w2n u-inputStart) bytes (n2w 0))
 else if (outputStart <=? w2n u) && (w2n u <? outputEnd)
 then Some (n2w 0) else None.
Lemma on_bus p n :
 guestHostMemory (p++zeros n)=bus p (n2w (LENGTH p+n)).
Proof.
 apply functional_extensionality;intro u.
 unfold guestHostMemory,bus. cbv zeta.
 destruct ((inputStart <=? w2n u) && (w2n u <? inputEnd));[|reflexivity].
 apply (f_equal (@Some word8)). unfold hostInputBytes.
 assert (Z:LENGTH (zeros n)=n) by apply LENGTH_REPLICATE. rewrite !len_app,!Z.
 apply known_prefix. intro i. apply known_prefix. intro j.
 change (nthN j ((p++zeros n)++zeros ((8-(LENGTH p+n) mod 8) mod 8)) (n2w 0)=nthN j p (n2w 0)).
 rewrite !zero_ext;reflexivity.
Qed.
Theorem to_bus i : exists p w, LENGTH p=visible /\
 declaredGasLimit p <= declaredGasLimit i /\ guestHostMemory i=bus p w.
Proof.
 destruct (full_rep i) as (j&(p&n&L&N&->)&G&D).
 exists p,(n2w (LENGTH p+n)). rewrite padded_limit in G.
 split;[exact L|]. split;[exact G|]. rewrite <- D. apply on_bus.
Qed.
Theorem from_bus p w : exists i, declaredGasLimit i=declaredGasLimit p /\ guestHostMemory i=bus p w.
Proof.
 exists (p++zeros (w2n (w-n2w (LENGTH p))%w)). split;[apply padded_limit|].
 rewrite on_bus,<-word_add_n2w,n2w_w2n. rewrite WORD_SUB_ADD2;reflexivity.
Qed.
Definition initial p w := panSem.set_ffi (initial_ffi_state sourceOracle (bus p w)) (sourceInitialState []).
Definition loaded p w s :=
 exists structs, panSem.decs_stcnames [] guestAst = Some structs /\
 panSem.evaluate_decls (panSem.set_structs structs (initial p w)) guestAst = Some s.
Lemma start i p w s : guestHostMemory i=bus p w -> (ready i s <-> loaded p w s).
Proof.
 intros D. unfold ready,loaded,initial,sourceInitialState,sourceFfi.
 rewrite D. reflexivity.
Qed.
Definition SmallBudget b :=
 forall p, LENGTH p=visible -> declaredGasLimit p<=200000000 ->
 forall w s, loaded p w s ->
 forall k o e, coveredOutcome o -> Minimal s entryName k o e -> k<=b.
Theorem equivalent b : EntryBudget b <-> SmallBudget b.
Proof.
 split.
 - intros H p L G w s R k o e C M. destruct (from_bus p w) as (i&Y&D).
   exact (H i ltac:(lia) s (proj2 (start _ _ _ _ D) R) k o e C M).
 - intros H i G s R k o e C M. destruct (to_bus i) as (p&w&L&Y&D).
   exact (H p L ltac:(lia) w s (proj1 (start _ _ _ _ D) R) k o e C M).
Qed.
