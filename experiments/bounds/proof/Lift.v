(** Quantitative adaptation of Galette asmProps and targetProps at the pinned revision. See derive.py. *)
From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.list.src Require Import rich_list.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import alist.
From Galette.HOL.src.relation Require Import relation.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require lab_to_target.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.cakeml.compiler.backend.semantics Require Import targetProps.
Open Scope N_scope.
Definition cost_encoder {a : N} {B C : Type} (cost : asm.asm a -> N) (t : asmProps.target a B C) : Prop :=
  target_ok t /\
  forall s1 i s2 ms,
    asm_step (config t) s1 i s2 /\ target_state_rel t s1 ms ->
    exists n, n+1 <= cost i /\ forall (env : N -> B -> B),
      interference_ok env (proj t s1.(mem_domain)) ->
      let pcs := all_pcs (LENGTH (encode (config t) i)) s1.(pc) in
      asserts n (fun k s => env (n - k) (next t s)) ms
        (fun ms' => state_ok t ms' /\
           (forall pc0, pc0 IN pcs 0 -> get_byte t ms' pc0 = get_byte t ms pc0) /\
           get_pc t ms' IN pcs (code_alignment (config t)))
        (fun ms' => target_state_rel t s2 ms') /\
      asserts2 (n + 1) (fun k => env (n + 1 - k)) (next t) ms
        (fun ms1 ms2 => forall x, x NOTIN s1.(mem_domain) ->
           get_byte t ms1 x = get_byte t ms2 x).

Section Bounded.
Context {a : N} {B C Ffi : Type}.
Variable cost : asm.asm a -> N.
Theorem cost_eval_step_find_next : forall (c : machine_config a B C) (s1 : asm_state a) ms1 (io : ffi_state Ffi) (i : asm.asm a),
  cost_encoder cost c.(target) /\
  c.(prog_addresses) = s1.(mem_domain) /\
  ffi_entry_pcs_disjoint c s1 (LENGTH (encode (config c.(target)) i)) /\
  interference_ok c.(next_interfer) (proj c.(target) s1.(mem_domain)) /\
  asm_step (config c.(target)) s1 i
    (asm i (s1.(pc) + n2w (LENGTH (encode (config c.(target)) i)))%w s1) /\
  target_state_rel c.(target) s1 ms1 ->
  exists l ms2, forall k,
    evaluate c io (k + l) ms1 = evaluate (shift_interfer l c) io k ms2 /\
    find_next_interference c io (k + l) ms1 =
      find_next_interference (shift_interfer l c) io k ms2 /\
    target_state_rel c.(target)
      (asm i (s1.(pc) + n2w (LENGTH (encode (config c.(target)) i)))%w s1) ms2 /\
    l <> 0 /\ l <= cost i.
Proof.
  intros c s1 ms1 io i ((Hok & Henc) & Hdm & Hdis & Hint & Hstep & Hrel).
  set (s2 := asm i (s1.(pc) + n2w (LENGTH (encode (config c.(target)) i)))%w s1) in *.
  destruct (Henc s1 i s2 ms1 (conj Hstep Hrel)) as [n [Hcost Hn]]. cbv zeta in Hn.
  pose proof Hstep as (Hb & _ & _ & _ & _ & _ & Hasm_ok).
  assert (Hne : encode (config c.(target)) i <> []).
  { apply enc_ok_not_empty. split; [exact (proj1 Hok)|exact Hasm_ok]. }
  assert (Hlen : 0 < LENGTH (encode (config c.(target)) i)).
  { destruct (encode (config c.(target)) i); [contradiction|cbn [LENGTH]; lia]. }
  destruct Hrel as (Rok & Rpc & Rmem & Rregs & Rfp).
  destruct (evaluate_EQ_evaluate_lemma n ms1 c s1.(mem_domain) i s1.(pc) s2 io) as [ms2 H].
  { split; [|split; [exact Rok|split; [exact Hdm|split; [exact Hint|split; [|split; [|split; [|split]]]]]]].
    - rewrite Rpc, Hdm. split.
      + pose proof (bytes_in_memory_in_domain _ _ _ _ 0 (conj Hb Hlen)) as Hd.
        rewrite (proj1 lemmas.WORD_ADD_0) in Hd. exact Hd.
      + intros Hm. unfold ffi_entry_pcs_disjoint in Hdis. rewrite DISJOINT_ALT in Hdis.
        apply (Hdis _ Hm). exists 0. rewrite (proj1 lemmas.WORD_ADD_0). split; [reflexivity|exact Hlen].
    - intros s ms (H1 & _). exact H1.
    - intros m1 m2 E. destruct (proj2 Hok m1 m2 s1 E) as (_ & E1 & E2 & E3).
      split; [exact E1|split; [exact E2|exact E3]].
    - intros env Henv.
      destruct (Hn (fun k => env (n - k))) as [Ha _].
      { intros j ms. apply Henv. }
      revert Ha. apply asserts_WEAKEN. intros j Hj. split; [|intros P; exact P].
      apply functional_extensionality; intros x. cbn beta. f_equal. lia.
    - destruct (Hn c.(next_interfer)) as [_ Ha2]; [exact Hint|].
      exact Ha2.
    - exists 0. rewrite N.mul_0_l, (proj1 lemmas.WORD_ADD_0). split; [exact Rpc|split; [exact Hlen|]].
      apply (bytes_in_memory_DIFF _ c.(prog_addresses) (set c.(ffi_entry_pcs))).
      split; [reflexivity|split; [|exact Hdis]].
      apply (bytes_in_memory_change_mem _ _ s1.(mem)). split; [rewrite Hdm; exact Hb|].
      intros m Hm. symmetry. apply Rmem.
      exact (bytes_in_memory_in_domain _ _ _ _ m (conj Hb Hm)). }
  exists (n + 1), ms2. intros k. destruct (H k) as (E1 & E2 & E3).
  split; [exact E1|split; [exact E2|split; [exact E3|lia]]].
Qed.

(*! HOL "cakeml/compiler/backend/semantics/targetPropsScript.sml" "cost_eval_step" *)
Theorem cost_eval_step : forall (c : machine_config a B C) (s1 : asm_state a) ms1 (io : ffi_state Ffi) (i : asm.asm a),
  cost_encoder cost c.(target) /\
  c.(prog_addresses) = s1.(mem_domain) /\
  ffi_entry_pcs_disjoint c s1 (LENGTH (encode (config c.(target)) i)) /\
  interference_ok c.(next_interfer) (proj c.(target) s1.(mem_domain)) /\
  asm_step (config c.(target)) s1 i
    (asm i (s1.(pc) + n2w (LENGTH (encode (config c.(target)) i)))%w s1) /\
  target_state_rel c.(target) s1 ms1 ->
  exists l ms2,
    (forall k, evaluate c io (k + l) ms1 = evaluate (shift_interfer l c) io k ms2) /\
    target_state_rel c.(target)
      (asm i (s1.(pc) + n2w (LENGTH (encode (config c.(target)) i)))%w s1) ms2 /\
    l <> 0 /\ l <= cost i.
Proof.
  intros c s1 ms1 io i H.
  destruct (cost_eval_step_find_next c s1 ms1 io i H) as (l & ms2 & H').
  exists l, ms2. split; [intros k; apply (H' k)|]. destruct (H' 0) as (_ & _ & H1 & H2).
  split; assumption.
Qed.

End Bounded.
