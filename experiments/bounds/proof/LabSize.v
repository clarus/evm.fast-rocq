From Galette Require Import Base Classical.
From Stdlib Require Import Setoid.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.relation Require Import relation.
From Galette.HOL.src.finite_maps Require Import alist sptree.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics.proofs Require Import evaluateProps.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require Import labLang lab_to_target.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem backendProps.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.compiler.backend.semantics Require Import labSem labProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require Import
  basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove
  code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
  mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.
From InitE.Target Require Import ReducedTypes Configuration ReducedEncoderCases.
From InitE.InitE Require Import SubmissionModel.
From Candidate Require Import Padding LabProof Width.
Open Scope N_scope.

(** Suffices to check a local syntactic property for each compiled line.
    Lengths are those carried by the encoded lab program, including padding. *)
Definition lineCheck {a} (line : line a) :=
 match line with
 | Label _ _ l => l =? 0
 | LabAsm Install _ _ _ => false
 | _ => line_length line <=? 24
 end.
Definition layoutCheck {a} (xs : list (sec a)) :=
 forallb (fun section => match section with Section_ _ ys => forallb lineCheck ys end) xs.
Lemma prepend_ok {a} k (x : line a) ys xs :
 layoutCheck (Section_ k (x::ys)::xs) = true ->
 lineCheck x = true /\ layoutCheck (Section_ k ys::xs) = true.
Proof.
 unfold layoutCheck. cbn [forallb]. rewrite !Bool.andb_true_iff. tauto.
Qed.
Lemma layout_props {a} (xs : list (sec a)) : layoutCheck xs = true ->
 (forall p, pos_val 0 p xs = p) /\
 (forall i p, pos_val (i+1) p xs <= pos_val i p xs + 24) /\ no_install xs.
Proof.
 induction xs as [|[k ys] xs IH].
 - intros _. split; [reflexivity|]. split; [intros;cbn [pos_val];lia|].
   intros i w bs n. discriminate.
 - induction ys as [|y ys IHy].
   + exact IH.
   + intros G. apply prepend_ok in G as [Y Z].
     destruct (IHy Z) as (A&B&C).
     assert (T : is_Label y = true -> line_length y = 0).
     { destruct y; cbn [is_Label] in *; try discriminate.
       cbn [lineCheck] in Y. apply N.eqb_eq in Y;intros _;subst;reflexivity. }
     assert (U : line_length y <= 24).
     { destruct y as [| |i]; [rewrite T by reflexivity;lia|apply N.leb_le;exact Y|].
       destruct i; try discriminate Y; apply N.leb_le;exact Y. }
     split.
     * intro p. rewrite (proj2 (proj2 (pos_val_def _ _ _ _ _ _))).
       destruct (is_Label y) eqn:E; [rewrite (T eq_refl),N.add_0_r; apply A|reflexivity].
     * split.
       -- intros i p. rewrite (proj2 (proj2 (pos_val_def (i+1) p k xs y ys))), (proj2 (proj2 (pos_val_def i p k xs y ys))).
          destruct (is_Label y); [apply B|].
          rewrite (proj2 (N.eqb_neq (i+1) 0) ltac:(lia)).
          replace (i+1-1) with i by lia. destruct (N.eqb_spec i 0) as [->|D].
          ++ rewrite A; lia.
          ++ replace i with (i-1+1) at 1 by lia. apply B.
       -- intros i w bs n. rewrite (proj2 (proj2 asm_fetch_aux_def)).
          destruct (is_Label y); [apply C|]. destruct (i =? 0); [|apply C].
          intro E. injection E as E; subst y. discriminate Y.
Qed.
Theorem layout_ok {a} (xs : list (sec a)) :
 layoutCheck xs = true -> narrow xs /\ no_install xs.
Proof. intros H. destruct (layout_props _ H) as (_&M&S). split; [intro i;apply M|exact S]. Qed.
