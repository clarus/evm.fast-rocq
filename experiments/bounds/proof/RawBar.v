From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words byte alignment.
From Galette.HOL.src.n_bit.words Require Import lemmas fcp_defs.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.finite_maps Require sptree.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang data_to_word.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend Require Import stack_alloc.
From Galette.cakeml.compiler.backend.proofs Require Import word_gcFunctions.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.

Section Basics.
Context {a : N} {cfg_t ffi_t : Type}.
Local Abbreviation state := (stackSem.state a cfg_t ffi_t).
Local Open Scope fmap_scope.

(** Galette-only: field-wise equality of states. *)
Lemma state_ext (s t : state) :
  regs s = regs t -> fp_regs s = fp_regs t -> store s = store t -> stack s = stack t ->
  stack_space s = stack_space t -> memory s = memory t -> mdomain s = mdomain t ->
  sh_mdomain s = sh_mdomain t -> bitmaps s = bitmaps t -> stackSem.compile s = stackSem.compile t ->
  compile_oracle s = compile_oracle t -> code_buffer s = code_buffer t ->
  data_buffer s = data_buffer t -> gc_fun s = gc_fun t -> use_stack s = use_stack t ->
  use_store s = use_store t -> use_alloc s = use_alloc t -> clock s = clock t ->
  code s = code t -> ffi s = ffi t -> ffi_save_regs s = ffi_save_regs t -> be s = be t ->
  s = t.
Proof. destruct s, t; cbn; intros; subst; reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "get_var_imm_case" *)
Local Theorem get_var_imm_case : forall ri (s : state),
  get_var_imm ri s = match ri with Reg n => get_var n s | Imm w => SOME (Word w) end.
Proof. intros [] s; reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "prog_comp_lemma" *)
Local Theorem prog_comp_lemma :
  @prog_comp a = fun '(n, p) => (n, FST (comp n (next_lab p 2) p)).
Proof. reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "FST_prog_comp" *)
Theorem FST_prog_comp : forall pp : N * prog a, FST (prog_comp pp) = FST pp.
Proof. intros [n p]; reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "lookup_IMP_lookup_compile" *)
Local Theorem lookup_IMP_lookup_compile : forall dest (s : state) x c,
  lookup dest (code s) = SOME x /\ dest <> gc_stub_location ->
  exists m1 n1, lookup dest (fromAList (compile c (toAList (code s)))) = SOME (FST (comp m1 n1 x)).
Proof.
  intros dest s x c [H Hd]. rewrite sptree.lookup_fromAList; unfold compile.
  rewrite ALOOKUP_APPEND. unfold stubs; cbn [ALOOKUP].
  destruct (decide (gc_stub_location = dest)) as [E|E]; [congruence|]. cbn beta iota.
  rewrite prog_comp_lemma, ALOOKUP_MAP_2, sptree.ALOOKUP_toAList, H. cbn.
  exists dest, (next_lab x 2); reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "find_code_IMP_lookup" *)
Local Theorem find_code_IMP_lookup : forall {K P : Type} dest (regs0 : fmap K (word_loc a)) (s : sptree.spt P) x,
  find_code dest regs0 s = SOME x ->
  exists k, lookup k s = SOME x /\ find_code (P:=P) dest regs0 = lookup k.
Proof.
  intros K P [d|r] regs0 s x H; cbn [find_code] in *.
  - exists d; split; [exact H|reflexivity].
  - destruct (FLOOKUP regs0 r) as [[w|l1 l2]|] eqn:EF; try discriminate.
    destruct (l2 =? 0) eqn:E; [|discriminate]. exists l1; split; [exact H|].
    apply functional_extensionality; intros cd; cbn [find_code]; rewrite EF, E; reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "find_code_regs_SUBMAP" *)
Theorem find_code_regs_SUBMAP {K : Type} `{EK : EqDecision K} : forall {P : Type} (r1 r2 : fmap K (word_loc a)) dest (c0 : sptree.spt P) x,
  r1 ⊑ r2 /\ find_code dest r1 c0 = SOME x -> find_code dest r2 c0 = SOME x.
Proof.
  intros P r1 r2 [d|r] c0 x [Hs H]; cbn [find_code] in *; [exact H|].
  destruct (FLOOKUP r1 r) as [v|] eqn:E; [|discriminate].
  rewrite (FLOOKUP_SUBMAP r1 r2 r v (conj Hs E)); exact H.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "get_labels_comp" *)
Theorem get_labels_comp : forall n p (e : prog a), get_labels e SUBSET get_labels (FST (comp n p e)).
Proof.
  intros n p e; revert p.
  induction e as [ret dest h Hr Hh|p1 p2 IH1 IH2|c0 r ri p1 p2 IH1 IH2|q IH|q Hq]
    using prog_nested_ind; intros m;
    repeat match goal with H : context [_ SUBSET _] |- _ => progress (unfold pred_set.SUBSET in H) end; red.
  - destruct ret as [[p1 [lr [l1 l2]]]|]; cbn [comp get_labels FST fst]; [|intros x Hx; apply NOT_IN_EMPTY in Hx; contradiction].
    specialize (Hr p1 _ eq_refl m). destruct (comp n m p1) as [q1 m1] eqn:E1. cbn [fst] in Hr.
    destruct h as [[p2 [k1 k2]]|].
    + specialize (Hh p2 _ eq_refl m1). destruct (comp n m1 p2) as [q2 m2] eqn:E2. cbn [fst get_labels] in *.
      intros x Hx; rewrite !IN_INSERT, !IN_UNION, !IN_INSERT in *; destruct Hx as [Hx|[Hx|[Hx|Hx]]]; auto.
    + cbn [fst get_labels]. intros x Hx; rewrite !IN_INSERT, !IN_UNION in *; destruct Hx as [Hx|[Hx|Hx]]; auto; apply NOT_IN_EMPTY in Hx; contradiction.
  - cbn [comp]. specialize (IH1 m). destruct (comp n m p1) as [q1 m1].
    specialize (IH2 m1). destruct (comp n m1 p2) as [q2 m2]. cbn [fst get_labels] in *.
    intros x Hx; rewrite !IN_UNION in *; destruct Hx as [Hx|Hx]; auto.
  - cbn [comp]. specialize (IH1 m). destruct (comp n m p1) as [q1 m1].
    specialize (IH2 m1). destruct (comp n m1 p2) as [q2 m2]. cbn [fst get_labels] in *.
    intros x Hx; rewrite !IN_UNION in *; destruct Hx as [Hx|Hx]; auto.
  - cbn [comp]. specialize (IH m). destruct (comp n m q) as [q1 m1]. exact IH.
  - destruct q; try contradiction; cbn [comp fst get_labels]; try (intros x Hx; exact Hx);
      intros x Hx; apply NOT_IN_EMPTY in Hx; contradiction.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "loc_check_compile" *)
Theorem loc_check_compile : forall (s : state) l1 l2 c,
  loc_check (code s) (l1, l2) /\
  (forall k prog0, lookup k (code s) = SOME prog0 -> k <> gc_stub_location) ->
  loc_check (fromAList (compile c (toAList (code s)))) (l1, l2).
Proof.
  intros s l1 l2 c [H Hk]; unfold loc_check in *.
  destruct H as [[-> Hd]|(n & e & He & Hl)].
  - left; split; [reflexivity|].
    apply sptree.domain_lookup in Hd as [v Hv].
    destruct (lookup_IMP_lookup_compile l1 s v c (conj Hv (Hk _ _ Hv))) as (m1 & n1 & E).
    apply sptree.domain_lookup; eexists; exact E.
  - right. destruct (lookup_IMP_lookup_compile n s e c (conj He (Hk _ _ He))) as (m1 & n1 & E).
    exists n, (FST (comp m1 n1 e)); split; [exact E|]. apply get_labels_comp, Hl.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "SUBMAP_DOMSUB_both" *)
Local Theorem SUBMAP_DOMSUB_both {K V : Type} `{EK : EqDecision K} : forall (A B : fmap K V) c0, A ⊑ B -> A \\ c0 ⊑ B \\ c0.
Proof.
  intros A B c0 H. apply (proj1 (SUBMAP_DOMSUB_gen A B c0)). eapply SUBMAP_TRANS; split; [apply SUBMAP_DOMSUB|exact H].
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "SUBMAP_FUPDATE_both" *)
Local Theorem SUBMAP_FUPDATE_both {K V : Type} `{EK : EqDecision K} : forall (A B : fmap K V) n v, A ⊑ B -> A |+ (n, v) ⊑ B |+ (n, v).
Proof. intros A B n v H; apply SUBMAP_mono_FUPDATE, SUBMAP_DOMSUB_both, H. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "ALOOKUP_prog_comp" *)
Theorem ALOOKUP_prog_comp : forall (xs : list (N * prog a)) a0 y,
  ALOOKUP xs a0 = SOME y -> ALOOKUP (MAP prog_comp xs) a0 = SOME (FST (comp a0 (next_lab y 2) y)).
Proof.
  intros xs a0 y H; rewrite prog_comp_lemma, ALOOKUP_MAP_2, H; reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "lookup_fromAList_prog_comp" *)
Theorem lookup_fromAList_prog_comp : forall x (s : state) p,
  lookup x (code s) = SOME p ->
  lookup x (fromAList (MAP prog_comp (toAList (code s)))) = SOME (FST (comp x (next_lab p 2) p)).
Proof.
  intros x s p H; rewrite sptree.lookup_fromAList; apply ALOOKUP_prog_comp.
  rewrite sptree.ALOOKUP_toAList; exact H.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "alloc_length_stack" *)
Theorem alloc_length_stack : forall (c0 : word a) (s : state) r t conf,
  alloc c0 s = (r, t) /\ gc_fun s = word_gc_fun conf /\ (forall w, r <> SOME (Halt w)) ->
  LENGTH (stack t) = LENGTH (stack s).
Proof.
  intros c0 s r t conf (H & Hg & Hr). unfold alloc, gc in H; cbv zeta in H.
  cbn [stack set_store set_store_fld bitmaps stack_space memory mdomain store gc_fun] in H.
  destruct (LENGTH (stack s) <? stack_space s) eqn:El; [injection H as <- <-; reflexivity|].
  destruct (enc_stack _ _) as [wl|] eqn:Ee; [|injection H as <- <-; reflexivity].
  rewrite Hg in H.
  destruct (word_gc_fun conf _) as [[wl2 [m st]]|] eqn:Eg; [|injection H as <- <-; reflexivity].
  destruct (dec_stack _ _ _) as [stk1|] eqn:Ed; [|injection H as <- <-; reflexivity].
  apply dec_stack_length in Ed.
  assert (Hlen : LENGTH (stack (set_memory m (set_regs FEMPTY (set_store_fld st
                   (set_stack (TAKE (stack_space s) (stack s) ++ stk1) s))))) = LENGTH (stack s)).
  { cbn [stack set_memory set_regs set_store_fld set_stack].
    apply N.ltb_ge in El. rewrite !LENGTH_length, app_length in *. rewrite TAKE_firstn, DROP_skipn in *.
    rewrite firstn_length, skipn_length in *. lia. }
  destruct (FLOOKUP _ AllocSize) as [w|]; [|injection H as <- <-; exact Hlen].
  destruct (has_space _ _) as [[]|]; injection H as <- <-; try exact Hlen.
  exfalso; eapply Hr; reflexivity.
Qed.

(** ** Instructions on bigger register maps (Galette-only helpers) *)

Lemma exp_nested_ind (P : wordLang.exp a -> Prop) :
  (forall w, P (wordLang.Const w)) -> (forall n, P (wordLang.Var n)) ->
  (forall nm, P (wordLang.Lookup nm)) -> (forall e, P e -> P (wordLang.Load e)) ->
  (forall op l, Forall P l -> P (wordLang.Op op l)) ->
  (forall sh e1 e2, P e1 -> P e2 -> P (wordLang.Shift sh e1 e2)) -> forall e, P e.
Proof.
  intros HC HV HL HLd HO HS.
  exact (fix IH e := match e with
    | wordLang.Const w => HC w | wordLang.Var n => HV n | wordLang.Lookup nm => HL nm
    | wordLang.Load e => HLd e (IH e)
    | wordLang.Op op l => HO op l ((fix go l : Forall P l :=
         match l with [] => Forall_nil _ | x :: l => Forall_cons _ (IH x) (go l) end) l)
    | wordLang.Shift sh e1 e2 => HS sh e1 e2 (IH e1) (IH e2) end).
Qed.

Lemma word_exp_mono : forall e (s t : state) w,
  word_exp s e = SOME w -> regs s ⊑ regs t -> store s = store t -> memory s = memory t ->
  mdomain s = mdomain t -> word_exp t e = SOME w.
Proof.
  intros e; induction e as [w0|n|nm|e IH|op l IH|sh e1 e2 IH1 IH2] using exp_nested_ind;
    intros s t w H Hr Hst Hm Hd; cbn [word_exp] in *; unfold mem_load in *.
  - exact H.
  - destruct (FLOOKUP (regs s) n) as [v|] eqn:E; [|discriminate].
    rewrite (FLOOKUP_SUBMAP _ _ _ _ (conj Hr E)); exact H.
  - rewrite <- Hst; exact H.
  - destruct (word_exp s e) as [x|] eqn:E; [|discriminate].
    rewrite (IH s t x E Hr Hst Hm Hd), <- Hm, <- Hd; exact H.
  - assert (HM : forall l, Forall (fun e => forall (s t : state) w, word_exp s e = SOME w -> regs s ⊑ regs t ->
               store s = store t -> memory s = memory t -> mdomain s = mdomain t -> word_exp t e = SOME w) l ->
               EVERY IS_SOME (MAP (word_exp s) l) = true ->
               MAP (word_exp t) l = MAP (word_exp s) l).
    { intros l0 HF; induction HF as [|x l0 Hx HF IHF]; [reflexivity|].
      cbn [MAP EVERY]; intros He; apply andb_prop in He as [He1 He2].
      destruct (word_exp s x) as [v|] eqn:Ex; [|discriminate].
      rewrite (Hx s t v Ex Hr Hst Hm Hd), (IHF He2); reflexivity. }
    destruct (EVERY IS_SOME (MAP (word_exp s) l)) eqn:Ev; [|discriminate].
    rewrite (HM l IH Ev), Ev; exact H.
  - destruct (word_exp s e1) as [x1|] eqn:E1; [|discriminate].
    destruct (word_exp s e2) as [x2|] eqn:E2; [|discriminate].
    rewrite (IH1 s t x1 E1 Hr Hst Hm Hd), (IH2 s t x2 E2 Hr Hst Hm Hd); exact H.
Qed.

Lemma get_vars_mono : forall vs (s t : state) xs,
  get_vars vs s = SOME xs -> regs s ⊑ regs t -> get_vars vs t = SOME xs.
Proof.
  induction vs as [|v vs IH]; intros s t xs H Hr; cbn [get_vars] in *; [exact H|].
  unfold get_var in *. destruct (FLOOKUP (regs s) v) as [x|] eqn:E; [|discriminate].
  rewrite (FLOOKUP_SUBMAP _ _ _ _ (conj Hr E)).
  destruct (get_vars vs s) as [ys|] eqn:E2; [|discriminate]. rewrite (IH s t ys E2 Hr); exact H.
Qed.

Lemma inst_regs : forall (i : asm.inst a) (s t : state) R,
  inst i s = SOME t -> regs s ⊑ R ->
  exists R', inst i (set_regs R s) = SOME (set_regs R' t) /\ regs t ⊑ R'.
Proof.
  intros i s t R H Hs.
  destruct i as [| | x | m r [ad w] | f]; [| | destruct x as [? ? ? ri|? ? ? ri| | | | | |] |
    destruct m | destruct f];
    try (destruct ri);
    cbn [inst] in H |- *; unfold assign, mem_store, mem_load, get_var, get_fp_var in *;
    stk_split H; try discriminate H;
    repeat match goal with
           | E : (if classical_dec _ then _ else _) = SOME _ |- _ =>
               destruct (classical_dec _); [injection E as E|discriminate]
           end;
    try (injection H as <-);
    repeat match goal with
           | E : word_exp s ?e = SOME ?w |- _ =>
               rewrite (word_exp_mono e s (set_regs R s) w E Hs eq_refl eq_refl eq_refl); clear E
           | E : get_vars ?l s = SOME ?w |- _ =>
               rewrite (get_vars_mono l s (set_regs R s) w E Hs); clear E
           | E : FLOOKUP (regs s) ?r = SOME ?v |- _ =>
               cbn [regs set_regs]; rewrite (FLOOKUP_SUBMAP _ _ _ _ (conj Hs E)); clear E
           end;
    cbn [regs fp_regs memory mdomain be set_regs] in *;
    repeat match goal with
           | E : ?X = ?v |- context [?X] =>
               lazymatch v with SOME _ => idtac | NONE => idtac | true => idtac | false => idtac
                 | left _ => idtac | right _ => idtac end;
               rewrite E; cbn beta iota zeta
           end;
    try (eexists; split; [reflexivity|]);
    cbn [regs set_var set_fp_var set_regs set_fp_regs set_memory];
    repeat (first [apply SUBMAP_FUPDATE_both | exact Hs]).
  all: destruct (classical_dec _) as [?|Hn]; [|contradiction]; cbn beta iota; subst;
    eexists; (split; [reflexivity|]); cbn [regs set_var set_regs set_memory];
    repeat (first [apply SUBMAP_FUPDATE_both | exact Hs]).
Qed.

Lemma inst_stack_data : forall (i : asm.inst a) (s t : state),
  inst i s = SOME t -> stack t = stack s /\ data_buffer t = data_buffer s /\ code t = code s /\
  compile_oracle t = compile_oracle s /\ bitmaps t = bitmaps s.
Proof.
  intros i s t H.
  destruct i as [| | x | m r [ad w] | f]; [| | destruct x | destruct m | destruct f];
    cbn [inst] in H; unfold assign, mem_store in H; stk_split H; try discriminate;
    repeat match goal with
           | E : (if classical_dec _ then _ else _) = SOME _ |- _ =>
               destruct (classical_dec _); [injection E as <-|discriminate]
           end;
    injection H as <-; stk_fields; repeat split.
Qed.

(** Galette-only: the fields that [stack_alloc] changes (except the
    registers). *)
Definition frame (K : sptree.spt (prog a)) (Cr : cfg_t -> list (N * prog a) -> option (list word8 * cfg_t))
    (O : N -> cfg_t * (list (N * prog a) * list (word a))) (g : wordSem.gc_fun_type a) (X : state) : state :=
  set_code K (set_compile Cr (set_compile_oracle O (set_use_alloc false (set_use_store true
    (set_use_stack true (set_gc_fun g X)))))).

Lemma inst_frame : forall (i : asm.inst a) X K Cr O g,
  inst i (frame K Cr O g X) = OPTION_MAP (frame K Cr O g) (inst i X).
Proof.
  intros i X K Cr O g.
  assert (Hw : forall e, word_exp (frame K Cr O g X) e = word_exp X e) by (apply word_exp_cong; reflexivity).
  assert (Hv : forall l, get_vars l (frame K Cr O g X) = get_vars l X).
  { induction l as [|v l IH]; cbn [get_vars]; [reflexivity|]. rewrite IH; reflexivity. }
  destruct i as [| | x | m r [ad w] | f]; [| | destruct x | destruct m | destruct f];
    cbn [inst]; unfold assign; rewrite ?Hw, ?Hv; try reflexivity;
    unfold get_var, mem_load, mem_store, get_fp_var; cbn [regs fp_regs memory mdomain be frame
      set_code set_compile set_compile_oracle set_use_alloc set_use_store set_use_stack set_gc_fun];
    repeat (match goal with
            | |- context [classical_dec ?P] => destruct (classical_dec P); cbn beta iota
            | |- context [match ?x with _ => _ end] => destruct x eqn:?; cbn beta iota zeta
            end);
    reflexivity.
Qed.

(** Galette-only: the state [stack_alloc]'s code runs in. *)
Definition tr (compile_rest : cfg_t -> list (N * prog a) -> option (list word8 * cfg_t))
    (anything : wordSem.gc_fun_type a) (c : config) (R : fmap N (word_loc a)) (s : state) : state :=
  frame (fromAList (compile c (toAList (code s)))) compile_rest
    ((I ## (MAP prog_comp ## I)) ∘ compile_oracle s) anything (set_regs R s).

(** HOL's free variables are quantified first. *)
(*! HOL "cakeml/compiler/backend/proofs/stack_allocProofScript.sml" "inst_correct" *)
Local Theorem inst_correct : forall (i : asm.inst a) (s t : state) regs0 compile_rest anything c,
  inst i s = SOME t /\
  LENGTH (stack s) * (dimindex a DIV 8) < dimword a /\
  LENGTH (wordSem.buffer_buffer (data_buffer s)) + (LENGTH (bitmaps s) + wordSem.space_left (data_buffer s)) <
    dimword a - 1 /\
  regs s ⊑ regs0 ->
  exists regs1,
    inst i (set_code (fromAList (compile c (toAList (code s))))
             (set_use_alloc false (set_use_store true (set_use_stack true (set_gc_fun anything
               (set_compile_oracle ((I ## (MAP prog_comp ## I)) ∘ compile_oracle s)
                 (set_compile compile_rest (set_regs regs0 s)))))))) =
    SOME (set_code (fromAList (compile c (toAList (code t))))
             (set_use_alloc false (set_use_store true (set_use_stack true (set_gc_fun anything
               (set_compile_oracle ((I ## (MAP prog_comp ## I)) ∘ compile_oracle t)
                 (set_compile compile_rest (set_regs regs1 t)))))))) /\
    regs t ⊑ regs1 /\
    LENGTH (stack t) * (dimindex a DIV 8) < dimword a /\
    LENGTH (wordSem.buffer_buffer (data_buffer t)) + (LENGTH (bitmaps t) + wordSem.space_left (data_buffer t)) <
      dimword a - 1.
Proof.
  intros i s t regs0 compile_rest anything c (H & H1 & H2 & Hs).
  destruct (inst_regs i s t regs0 H Hs) as (R' & HR & HR').
  pose proof (inst_stack_data i s t H) as (Est & Edb & Ecd & Eor & Ebm).
  exists R'.
  change (inst i (tr compile_rest anything c regs0 s) = SOME (tr compile_rest anything c R' t) /\
          regs t ⊑ R' /\ LENGTH (stack t) * (dimindex a DIV 8) < dimword a /\
          LENGTH (wordSem.buffer_buffer (data_buffer t)) + (LENGTH (bitmaps t) +
            wordSem.space_left (data_buffer t)) < dimword a - 1).
  unfold tr; rewrite inst_frame, HR; cbn [OPTION_MAP option_map].
  rewrite Ecd, Eor, Est, Edb, Ebm. repeat split; assumption.
Qed.

(** Rewriting the projections and updates of [tr] (Galette-only). *)
Lemma fp_regs_tr cr g c R s : fp_regs (tr cr g c R s) = fp_regs s. Proof. reflexivity. Qed.
Lemma store_tr cr g c R s : store (tr cr g c R s) = store s. Proof. reflexivity. Qed.
Lemma stack_tr cr g c R s : stack (tr cr g c R s) = stack s. Proof. reflexivity. Qed.
Lemma stack_space_tr cr g c R s : stack_space (tr cr g c R s) = stack_space s. Proof. reflexivity. Qed.
Lemma memory_tr cr g c R s : memory (tr cr g c R s) = memory s. Proof. reflexivity. Qed.
Lemma mdomain_tr cr g c R s : mdomain (tr cr g c R s) = mdomain s. Proof. reflexivity. Qed.
Lemma sh_mdomain_tr cr g c R s : sh_mdomain (tr cr g c R s) = sh_mdomain s. Proof. reflexivity. Qed.
Lemma bitmaps_tr cr g c R s : bitmaps (tr cr g c R s) = bitmaps s. Proof. reflexivity. Qed.
Lemma code_buffer_tr cr g c R s : code_buffer (tr cr g c R s) = code_buffer s. Proof. reflexivity. Qed.
Lemma data_buffer_tr cr g c R s : data_buffer (tr cr g c R s) = data_buffer s. Proof. reflexivity. Qed.
Lemma clock_tr cr g c R s : clock (tr cr g c R s) = clock s. Proof. reflexivity. Qed.
Lemma ffi_tr cr g c R s : ffi (tr cr g c R s) = ffi s. Proof. reflexivity. Qed.
Lemma ffi_save_regs_tr cr g c R s : ffi_save_regs (tr cr g c R s) = ffi_save_regs s. Proof. reflexivity. Qed.
Lemma be_tr cr g c R s : be (tr cr g c R s) = be s. Proof. reflexivity. Qed.
Lemma regs_tr cr g c R s : regs (tr cr g c R s) = R. Proof. reflexivity. Qed.
Lemma compile_tr cr g c R s : stackSem.compile (tr cr g c R s) = cr. Proof. reflexivity. Qed.
Lemma compile_oracle_tr cr g c R s : compile_oracle (tr cr g c R s) = (I ## (MAP prog_comp ## I)) ∘ compile_oracle s. Proof. reflexivity. Qed.
Lemma code_tr cr g c R s : code (tr cr g c R s) = fromAList (compile c (toAList (code s))). Proof. reflexivity. Qed.
Lemma gc_fun_tr cr g c R s : gc_fun (tr cr g c R s) = g. Proof. reflexivity. Qed.
Lemma use_stack_tr cr g c R s : use_stack (tr cr g c R s) = true. Proof. reflexivity. Qed.
Lemma use_store_tr cr g c R s : use_store (tr cr g c R s) = true. Proof. reflexivity. Qed.
Lemma use_alloc_tr cr g c R s : use_alloc (tr cr g c R s) = false. Proof. reflexivity. Qed.
Lemma set_clock_tr cr g c R s k : set_clock k (tr cr g c R s) = tr cr g c R (set_clock k s). Proof. reflexivity. Qed.
Lemma set_stack_tr cr g c R s k : set_stack k (tr cr g c R s) = tr cr g c R (set_stack k s). Proof. reflexivity. Qed.
Lemma set_stack_space_tr cr g c R s k : set_stack_space k (tr cr g c R s) = tr cr g c R (set_stack_space k s). Proof. reflexivity. Qed.
Lemma set_memory_tr cr g c R s k : set_memory k (tr cr g c R s) = tr cr g c R (set_memory k s). Proof. reflexivity. Qed.
Lemma set_store_fld_tr cr g c R s k : set_store_fld k (tr cr g c R s) = tr cr g c R (set_store_fld k s). Proof. reflexivity. Qed.
Lemma set_fp_regs_tr cr g c R s k : set_fp_regs k (tr cr g c R s) = tr cr g c R (set_fp_regs k s). Proof. reflexivity. Qed.
Lemma set_ffi_tr cr g c R s k : set_ffi k (tr cr g c R s) = tr cr g c R (set_ffi k s). Proof. reflexivity. Qed.
Lemma set_code_buffer_tr cr g c R s k : set_code_buffer k (tr cr g c R s) = tr cr g c R (set_code_buffer k s). Proof. reflexivity. Qed.
Lemma set_data_buffer_tr cr g c R s k : set_data_buffer k (tr cr g c R s) = tr cr g c R (set_data_buffer k s). Proof. reflexivity. Qed.
Lemma set_bitmaps_tr cr g c R s k : set_bitmaps k (tr cr g c R s) = tr cr g c R (set_bitmaps k s). Proof. reflexivity. Qed.
Lemma dec_clock_tr cr g c R s : dec_clock (tr cr g c R s) = tr cr g c R (dec_clock s). Proof. reflexivity. Qed.
Lemma set_store_tr cr g c R s v x : set_store v x (tr cr g c R s) = tr cr g c R (set_store v x s). Proof. reflexivity. Qed.
Lemma set_fp_var_tr cr g c R s v x : set_fp_var v x (tr cr g c R s) = tr cr g c R (set_fp_var v x s). Proof. reflexivity. Qed.
Lemma set_var_tr cr g c R s v x : set_var v x (tr cr g c R s) = tr cr g c (R |+ (v, x)) (set_var v x s). Proof. reflexivity. Qed.
Lemma set_regs_tr cr g c R s X : set_regs X (tr cr g c R s) = tr cr g c X (set_regs X s). Proof. reflexivity. Qed.
Lemma empty_env_tr cr g c R s : empty_env (tr cr g c R s) = tr cr g c FEMPTY (empty_env s). Proof. reflexivity. Qed.
Lemma unset_var_tr cr g c R s v : unset_var v (tr cr g c R s) = tr cr g c (R \\ v) (unset_var v s). Proof. reflexivity. Qed.


Lemma get_var_tr cr g c R (s : state) v x : get_var v s = SOME x -> regs s ⊑ R -> get_var v (tr cr g c R s) = SOME x.
Proof. intros H Hs; unfold get_var in *; rewrite regs_tr; exact (FLOOKUP_SUBMAP _ _ _ _ (conj Hs H)). Qed.

Lemma get_var_imm_tr cr g c R (s : state) ri x :
  get_var_imm ri s = SOME x -> regs s ⊑ R -> get_var_imm ri (tr cr g c R s) = SOME x.
Proof. destruct ri; cbn [get_var_imm]; [apply get_var_tr|intros H _; exact H]. Qed.

Lemma word_exp_tr cr g c R (s : state) e w :
  word_exp s e = SOME w -> regs s ⊑ R -> word_exp (tr cr g c R s) e = SOME w.
Proof. intros H Hs; exact (word_exp_mono e s (tr cr g c R s) w H Hs eq_refl eq_refl eq_refl). Qed.

Lemma get_vars_tr cr g c R (s : state) l xs :
  get_vars l s = SOME xs -> regs s ⊑ R -> get_vars l (tr cr g c R s) = SOME xs.
Proof. intros H Hs; exact (get_vars_mono l s (tr cr g c R s) xs H Hs). Qed.

End Basics.

Create HintDb tre.
#[global] Hint Rewrite @fp_regs_tr @store_tr @stack_tr @stack_space_tr @memory_tr @mdomain_tr @sh_mdomain_tr @bitmaps_tr @code_buffer_tr @data_buffer_tr @clock_tr @ffi_tr @ffi_save_regs_tr @be_tr @regs_tr @compile_tr @compile_oracle_tr @code_tr @gc_fun_tr @use_stack_tr @use_store_tr @use_alloc_tr @set_clock_tr @set_stack_tr @set_stack_space_tr @set_memory_tr @set_store_fld_tr @set_fp_regs_tr @set_ffi_tr @set_code_buffer_tr @set_data_buffer_tr @set_bitmaps_tr @dec_clock_tr @set_store_tr @set_fp_var_tr @set_var_tr @set_regs_tr @empty_env_tr @unset_var_tr : tre.

(** ** Symbolic execution of stackLang code (Galette-only) *)


Fixpoint fixed_code {a : N} (p : prog a) : bool :=
  match p with
  | Alloc _ | StoreConsts _ _ (Some _) => false
  | Seq p1 p2 => fixed_code p1 && fixed_code p2
  | If c r ri p1 p2 => fixed_code p1 && fixed_code p2
  | Loop p1 => fixed_code p1
  | Call x1 _ x2 =>
      match x1 with SOME (y, _) => fixed_code y | NONE => true end &&
      match x2 with SOME (y, _) => fixed_code y | NONE => true end
  | _ => true
  end.

Section CC.
Context {a : N} {cfg_t ffi_t : Type}.
Local Abbreviation state := (stackSem.state a cfg_t ffi_t).
Local Open Scope fmap_scope.
Variables (compile_rest : cfg_t -> list (N * prog a) -> option (list word8 * cfg_t))
  (anything : wordSem.gc_fun_type a) (c : config).

Local Abbreviation TR := (tr compile_rest anything c).

Definition LST (s : state) : Prop := LENGTH (stack s) * (dimindex a DIV 8) < dimword a.
Definition LBD (s : state) : Prop :=
  LENGTH (bitmaps s) + LENGTH (wordSem.buffer_buffer (data_buffer s)) + wordSem.space_left (data_buffer s) <
  dimword a - 1.
Definition CI (s : state) : Prop :=
  (forall k prog0, lookup k (code s) = SOME prog0 -> k <> gc_stub_location /\ fixed_code prog0) /\
  (forall n k p, MEM (k, p) (FST (SND (compile_oracle s n))) -> k <> gc_stub_location /\ fixed_code p) /\
  gc_fun s = word_gc_fun c /\ use_alloc s /\ LST s /\ use_stack s /\ LBD s /\
  stackSem.compile s = (fun c0 => compile_rest c0 ∘ MAP prog_comp).



Definition CIc (s : state) : Prop :=
  (forall k prog0, lookup k (code s) = SOME prog0 -> k <> gc_stub_location /\ fixed_code prog0) /\
  (forall n k p, MEM (k, p) (FST (SND (compile_oracle s n))) -> k <> gc_stub_location /\ fixed_code p).

Lemma lookup_FOLDL_union_IMP : forall (l : list (sptree.spt (prog a))) acc k v,
  lookup k (FOLDL sptree.union acc l) = SOME v -> lookup k acc = SOME v \/ exists t, In t l /\ lookup k t = SOME v.
Proof.
  induction l as [|x l IH]; intros acc k v H; cbn [FOLDL] in H; [left; exact H|].
  destruct (IH _ _ _ H) as [H1|(t & Ht & H2)].
  - rewrite sptree.lookup_union in H1. destruct (lookup k acc) eqn:E; [left; exact H1|].
    right; exists x; split; [left; reflexivity|exact H1].
  - right; exists t; split; [right; exact Ht|exact H2].
Qed.

Lemma CIc_evaluate (p : prog a) (s s1 : state) r :
  evaluate (p, s) = (r, s1) -> CIc s -> CIc s1.
Proof.
  intros H [H1 H2]. destruct (evaluate_code_bitmaps p s r s1 H) as (k & Eo & Ec & _).
  split.
  - intros k0 p0 Hl; rewrite Ec in Hl. apply lookup_FOLDL_union_IMP in Hl as [Hl|(t & Ht & Hl)];
      [exact (H1 _ _ Hl)|].
    apply in_map_iff in Ht as (x & <- & Hx).
    apply In_GENLIST_iff in Hx as (i & Hi & ->). cbn in Hl.
    rewrite sptree.lookup_fromAList in Hl. apply ALOOKUP_In in Hl.
    apply (H2 i); unfold is_true; rewrite MEM_In; exact Hl.
  - intros n0 k0 p0 Hm; rewrite Eo in Hm; unfold shift_seq in Hm. exact (H2 _ _ _ Hm).
Qed.


Lemma set_clock_same (s : state) : set_clock (clock s) s = s.
Proof. destruct s; reflexivity. Qed.

Ltac rw_reads Hs :=
  repeat match goal with
         | E : get_var ?v ?s = SOME ?x |- context [get_var ?v (TR ?R ?s)] =>
             rewrite (get_var_tr compile_rest anything c R s v x E Hs)
         | E : get_var_imm ?v ?s = SOME ?x |- context [get_var_imm ?v (TR ?R ?s)] =>
             rewrite (get_var_imm_tr compile_rest anything c R s v x E Hs)
         | E : word_exp ?s ?e = SOME ?x |- context [word_exp (TR ?R ?s) ?e] =>
             rewrite (word_exp_tr compile_rest anything c R s e x E Hs)
         | E : FLOOKUP (regs ?s) ?v = SOME ?x |- context [FLOOKUP ?R ?v] =>
             rewrite (FLOOKUP_SUBMAP _ _ _ _ (conj Hs E))
         end.

Ltac fin_sub Hs :=
  cbn [regs set_var set_regs set_store set_store_fld set_fp_var set_memory set_stack set_stack_space
       set_ffi set_fp_regs set_code_buffer set_data_buffer set_bitmaps set_clock dec_clock empty_env
       unset_var];
  repeat (first [exact Hs | apply SUBMAP_FUPDATE_both | apply SUBMAP_REFL | apply SUBMAP_DOMSUB_both
                 | apply SUBMAP_DRESTRICT_MONOTONE; split; [|intros ? ?; assumption]]).

Lemma LENGTH_LUPDATE' {B} (v : B) : forall l n, LENGTH (LUPDATE v n l) = LENGTH l.
Proof.
  induction l as [|x l IH]; intros n; [reflexivity|]. cbn [LUPDATE].
  destruct (n =? 0); rewrite !LENGTH_length in *; cbn [length]; [reflexivity|].
  specialize (IH (PRE n)); rewrite LENGTH_length in IH; lia.
Qed.

Lemma buffer_write_LBD {b} (db : wordSem.buffer a b) w x db' :
  wordSem.buffer_write db w x = SOME db' ->
  LENGTH (wordSem.buffer_buffer db') + wordSem.space_left db' =
  LENGTH (wordSem.buffer_buffer db) + wordSem.space_left db.
Proof.
  unfold wordSem.buffer_write; destruct (_ && _) eqn:E; [|discriminate]. intros H; injection H as <-.
  apply andb_prop in E as [_ E]. apply N.ltb_lt in E. cbn [wordSem.buffer_buffer wordSem.space_left].
  rewrite !LENGTH_length, length_app, Nat2N.inj_add. cbn [length]. lia.
Qed.

Ltac fin_len :=
  repeat match goal with E : wordSem.buffer_write _ _ _ = SOME _ |- _ =>
    apply buffer_write_LBD in E end;
  split; [unfold LBD in *; stk_fields; first [assumption | lia]|];
  intros Hh; first [exfalso; eapply Hh; reflexivity
                   | unfold LST in *; stk_fields;
                     first [ assumption | rewrite LENGTH_LUPDATE'; assumption
                           | cbn; pose proof (ZERO_LT_dimword a); lia]].

Lemma tr_set_regs R X (s : state) : TR R (set_regs X s) = TR R s.
Proof. reflexivity. Qed.
Hint Rewrite tr_set_regs : tre.

Lemma sh_mem_op_tr op r ad (s t : state) res R :
  sh_mem_op op r ad s = (res, t) -> res <> SOME Error -> regs s ⊑ R ->
  exists R', sh_mem_op op r ad (TR R s) = (res, TR R' t) /\ regs t ⊑ R' /\
    stack t = stack s /\ data_buffer t = data_buffer s /\ bitmaps t = bitmaps s.
Proof.
  intros H Hr Hs; destruct op; cbn [sh_mem_op] in *;
    unfold sh_mem_load, sh_mem_store, sh_mem_load_byte, sh_mem_store_byte, sh_mem_load16,
      sh_mem_store16, sh_mem_load32, sh_mem_store32 in *;
    stk_split H; try (injection H as <- _; exfalso; apply Hr; reflexivity); injection H as <- <-;
    rw_reads Hs; autorewrite with tre; cbn beta iota zeta;
    repeat match goal with E : ?X = ?v |- context [?X] =>
      lazymatch v with SOME _ => idtac | NONE => idtac | left _ => idtac | right _ => idtac
        | FFI_return _ _ => idtac | FFI_final _ => idtac end; rewrite E; cbn beta iota zeta end;
    autorewrite with tre; (eexists; split; [reflexivity|]); (split; [fin_sub Hs|]);
    stk_fields; repeat split.
Qed.

Lemma CI_step (p : prog a) (s s1 : state) r :
  evaluate (p, s) = (r, s1) -> CI s -> LBD s1 -> LST s1 -> CI s1.
Proof.
  intros H (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8) Hb Hl.
  destruct (CIc_evaluate p s s1 r H (conj H1 H2)) as [C1 C2].
  pose proof (evaluate_consts p s r s1 H) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  refine (conj C1 (conj C2 _)). unfold is_true in *; repeat split; try assumption; congruence.
Qed.

Lemma CI_set_clock (s : state) k : CI s -> CI (set_clock k s).
Proof. unfold CI, LBD, LST; stk_fields; intros H; exact H. Qed.

Lemma CI_dec_clock (s : state) : CI s -> CI (dec_clock s).
Proof. apply CI_set_clock. Qed.

Lemma alloc_co (w : word a) (s : state) X Y :
  alloc w (set_compile X (set_compile_oracle Y s)) =
  (I ## (fun t => set_compile X (set_compile_oracle Y t))) (alloc w s).
Proof.
  unfold alloc.
  assert (Hg : gc (set_store AllocSize (Word w) (set_compile X (set_compile_oracle Y s))) =
               OPTION_MAP (fun t => set_compile X (set_compile_oracle Y t)) (gc (set_store AllocSize (Word w) s)))
    by (unfold gc; stk_fields; stk_split_goal; reflexivity).
  rewrite Hg; destruct (gc (set_store AllocSize (Word w) s)) as [s1|]; cbn [OPTION_MAP option_map];
    [|reflexivity].
  stk_fields; stk_split_goal; reflexivity.
Qed.

Ltac submap_tac Hs :=
  unfold SUBMAP in *; intros ?k ?v ?Hk;
  repeat (rewrite ?FLOOKUP_UPDATE, ?DOMSUB_FLOOKUP_THM in *;
          first [ match goal with |- context [decide ?P] => destruct (decide P) end
                | match goal with H : context [decide ?P] |- _ => destruct (decide P) end ]);
  try congruence; try discriminate; apply Hs; assumption.

Lemma store_const_sem_tr t1 t2 (s t : state) r R :
  store_const_sem t1 t2 s = (r, t) -> r <> SOME Error -> regs s ⊑ R -> use_alloc s = true ->
  exists R', store_const_sem t1 t2 (TR R s) = (r, TR R' t) /\ regs t ⊑ R' /\
    stack t = stack s /\ bitmaps t = bitmaps s /\ data_buffer t = data_buffer s.
Proof.
  intros H Hr Hs Hua. unfold store_const_sem in *.
  stk_split H; try (injection H as <- _; exfalso; apply Hr; reflexivity); try discriminate Hua.
  injection H as <- <-. subst.
  repeat match goal with E : get_var ?v s = SOME ?x |- _ =>
    rewrite (get_var_tr compile_rest anything c R s v x E Hs); clear E end.
  autorewrite with tre.
  repeat match goal with E : ?X = ?v |- context [?X] =>
    lazymatch v with SOME _ => idtac | NONE => idtac | true => idtac | false => idtac end;
    rewrite E; cbn beta iota zeta end.
  autorewrite with tre.
  cbn [combin.I]. eexists. unfold unset_var. rewrite tr_set_regs.
  split; [reflexivity|]. split; [|stk_fields; repeat split].
  cbn [regs set_regs set_var set_memory]. submap_tac Hs.
Qed.

Lemma compile_union_code (cd : sptree.spt (prog a)) progs :
  sptree.union (fromAList (compile c (toAList cd))) (fromAList (MAP prog_comp progs)) =
  fromAList (compile c (toAList (sptree.union cd (fromAList progs)))).
Proof.
  apply sptree.spt_eq_thm; [split; [apply sptree.wf_union; split; apply sptree.wf_fromAList|apply sptree.wf_fromAList]|].
  intros k. rewrite sptree.lookup_union, !sptree.lookup_fromAList. unfold compile; rewrite !ALOOKUP_APPEND.
  destruct (ALOOKUP (stubs c) k); [reflexivity|].
  rewrite (prog_comp_lemma), !ALOOKUP_MAP_2, !sptree.ALOOKUP_toAList, sptree.lookup_union,
    sptree.lookup_fromAList.
  destruct (lookup k cd); reflexivity.
Qed.

Lemma buffer_flush_eq {b} (db : wordSem.buffer a b) w1 w2 d db' :
  wordSem.buffer_flush db w1 w2 = SOME (d, db') ->
  d = wordSem.buffer_buffer db /\ wordSem.buffer_buffer db' = [] /\ wordSem.space_left db' = wordSem.space_left db.
Proof.
  unfold wordSem.buffer_flush; destruct (_ && _); [|discriminate]. intros H; injection H as <- <-.
  repeat split; reflexivity.
Qed.

Lemma CI_set_var (s : state) v x : CI s -> CI (set_var v x s).
Proof. unfold CI, LBD, LST; stk_fields; intros H; exact H. Qed.

Lemma dec_set_var_clock_tr R (s : state) ck lr v : clock s <> 0 ->
  dec_clock (set_var lr v (set_clock (clock s + ck) (TR R s))) =
  set_clock (clock (dec_clock (set_var lr v s)) + ck) (TR (R |+ (lr, v)) (dec_clock (set_var lr v s))).
Proof. intros H; apply state_ext; unfold tr, frame; stk_fields; try reflexivity; lia. Qed.

Lemma dec_set_var_clock_tr' R (s : state) ck lr v : clock s <> 0 ->
  TR (R |+ (lr, v)) (dec_clock (set_var lr v (set_clock (clock s + ck) s))) =
  set_clock (clock (dec_clock (set_var lr v s)) + ck) (TR (R |+ (lr, v)) (dec_clock (set_var lr v s))).
Proof. intros H; apply state_ext; unfold tr, frame; stk_fields; try reflexivity; lia. Qed.

Lemma add_clock_tr (p : prog a) (X Y : state) r k :
  evaluate (p, X) = (r, Y) -> r <> SOME TimeOut ->
  evaluate (p, set_clock (clock X + k) X) = (r, set_clock (clock Y + k) Y).
Proof. intros H Hr; exact (evaluate_add_clock k p X r Y (conj H Hr)). Qed.

Lemma dec_set_clock_tr R (s : state) ck : clock s <> 0 ->
  dec_clock (set_clock (clock s + ck) (TR R s)) = set_clock (clock (dec_clock s) + ck) (TR R (dec_clock s)).
Proof. intros H; apply state_ext; unfold tr, frame; stk_fields; try reflexivity; lia. Qed.

Lemma dec_set_clock_tr' R (s : state) ck : clock s <> 0 ->
  TR R (dec_clock (set_clock (clock s + ck) s)) = set_clock (clock (dec_clock s) + ck) (TR R (dec_clock s)).
Proof. intros H; apply state_ext; unfold tr, frame; stk_fields; try reflexivity; lia. Qed.

Ltac rd_clk := rewrite ?get_var_set_clock, ?get_var_imm_with_const, ?regs_set_clock, ?code_set_clock,
  ?clock_set_clock, ?use_stack_set_clock, ?use_store_set_clock, ?use_alloc_set_clock.

Ltac simple_pre Hs Hr H :=
  exists 0; split; [reflexivity|]; rewrite N.add_0_r, set_clock_tr, set_clock_same;
  cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body];
  autorewrite with tre; cbn [negb andb orb]; cbn beta iota;
  stk_split H; try (injection H as <- _; exfalso; apply Hr; reflexivity);
  try (injection H as <- <-);
  repeat match goal with
         | E : orb _ _ = false |- _ => apply Bool.orb_false_iff in E as [? ?]
         | E : andb _ _ = true |- _ => apply andb_prop in E as [? ?]
         | E : negb _ = false |- _ => apply Bool.negb_false_iff in E
         | E : negb _ = true |- _ => apply Bool.negb_true_iff in E
         end;
  rw_reads Hs; autorewrite with tre; cbn beta iota zeta;
  repeat match goal with E : ?X = ?v |- context [?X] =>
    lazymatch v with SOME _ => idtac | NONE => idtac | true => idtac | false => idtac
      | left _ => idtac | right _ => idtac | FFI_return _ _ => idtac | FFI_final _ => idtac end;
    rewrite E; cbn beta iota zeta end;
  autorewrite with tre.

Ltac simple_case Hs Hr H :=
  simple_pre Hs Hr H; (eexists; split; [reflexivity|]; split; [fin_sub Hs|]; fin_len).


Lemma comp_correct_gen : forall (x : prog a * state) r t,
  evaluate x = (r, t) -> r <> SOME Error -> fixed_code (fst x) -> CI (snd x) ->
  forall m n regs0, regs (snd x) ⊑ regs0 ->
  exists ck, ck = 0 /\ exists regs1,
    evaluate (FST (comp n m (fst x)), set_clock (clock (snd x) + ck) (TR regs0 (snd x))) = (r, TR regs1 t) /\
    regs t ⊑ regs1 /\ LBD t /\ ((forall w, r <> SOME (Halt w)) -> LST t).
Proof.
  intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
  intros r t H Hr Ha Hci m n regs0 Hs; cbn [fst snd] in *.
  pose proof Hci as (Hcode & Hor & Hgc & Hua & Hlst & Hust & Hlbd & Hcomp).
  rewrite evaluate_eqn in H; destruct p; cbn [evaluate_body] in H.
  all: try (simple_case Hs Hr H; fail).
  1: { (* Inst *)
    destruct (inst i s) as [s1|] eqn:Ei; [|injection H as <- _; exfalso; apply Hr; reflexivity].
    injection H as <- <-. unfold LBD, LST in *.
    assert (Hlbd' : LENGTH (wordSem.buffer_buffer (data_buffer s)) + (LENGTH (bitmaps s) +
               wordSem.space_left (data_buffer s)) < dimword a - 1) by (clear -Hlbd; lia).
    destruct (inst_correct i s s1 regs0 compile_rest anything c
                (conj Ei (conj Hlst (conj Hlbd' Hs)))) as (R' & E & HR & Hl1 & Hl2).
    exists 0; split; [lia|]; exists R'. rewrite N.add_0_r, set_clock_tr, set_clock_same.
    cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
    replace (inst i (TR regs0 s)) with (SOME (TR R' s1)) by (symmetry; exact E).
    split; [reflexivity|]. split; [exact HR|]. split; [lia|intros _; exact Hl1]. }
  Ltac sg := match goal with |- ?g => idtac "GOAL" g end.
  10: { (* ShMemOp *)
    destruct a0 as [ad w]; cbn beta iota in H.
    destruct (word_exp s _) as [w0|] eqn:Ew; [|injection H as <- _; exfalso; apply Hr; reflexivity].
    destruct (clock s =? 0) eqn:Ec; [simple_case Hs Hr H|].
    destruct (sh_mem_op_tr m0 n0 w0 (dec_clock s) t r regs0 H Hr Hs) as (R' & E & HR & Hst & Hdb & Hbm).
    exists 0; split; [lia|]; exists R'. rewrite N.add_0_r, set_clock_tr, set_clock_same.
    cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
    rewrite (word_exp_tr compile_rest anything c regs0 s _ w0 Ew Hs); cbn beta iota.
    autorewrite with tre; rewrite Ec; cbn beta iota. rewrite E.
    split; [reflexivity|]; split; [exact HR|].
    unfold LBD, LST in *; rewrite Hst, Hdb, Hbm; stk_fields; split; [assumption|intros _; assumption]. }
  8: { (* LocValue *)
    destruct (classical_dec _) as [Hl|Hl]; [|injection H as <- _; exfalso; apply Hr; reflexivity].
    injection H as <- <-.
    assert (Hl' : loc_check (fromAList (compile c (toAList (code s)))) (n1, n2))
      by (apply loc_check_compile; split; [exact Hl|intros k p Hk; exact (proj1 (Hcode _ _ Hk))]).
    exists 0; split; [lia|]; exists (regs0 |+ (n0, Loc n1 n2)). rewrite N.add_0_r, set_clock_tr, set_clock_same.
    cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
    autorewrite with tre. destruct (classical_dec _) as [_|Hn]; [|contradiction].
    autorewrite with tre. split; [reflexivity|]. split; [fin_sub Hs|]. fin_len. }
  2: { (* Seq *)
    cbn [fixed_code] in Ha; apply andb_prop in Ha as [Ha1 Ha2].
    rewrite fix_clock_evaluate in H. destruct (evaluate (p1, s)) as [r1 s1] eqn:E1.
    pose proof (evaluate_clock _ _ _ _ E1) as Hc1.
    cbn [comp]. destruct (comp n m p1) as [q1 m1] eqn:Eq1. destruct (comp n m1 p2) as [q2 m2] eqn:Eq2.
    cbn [fst FST].
    destruct r1 as [r1|].
    - injection H as <- <-.
      destruct (IH (p1, s) ltac:(stk_eval_lt) _ s1 E1 Hr Ha1 Hci m n regs0 Hs) as (ck & Zerock & R1 & Ev & HR & Hb & Hl).
      cbn [fst snd] in Ev; rewrite Eq1 in Ev; cbn [fst] in Ev.
      exists ck; split; [lia|]; exists R1. rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate, Ev.
      split; [reflexivity|]. split; [exact HR|]. split; [exact Hb|exact Hl].
    - destruct (IH (p1, s) ltac:(stk_eval_lt) NONE s1 E1 ltac:(discriminate) Ha1 Hci m n regs0 Hs)
        as (ck1 & Zerock1 & R1 & Ev1 & HR1 & Hb1 & Hl1).
      cbn [fst snd] in Ev1; rewrite Eq1 in Ev1; cbn [fst] in Ev1.
      assert (Hci1 : CI s1) by (apply (CI_step p1 s s1 NONE E1 Hci Hb1); apply Hl1; discriminate).
      destruct (IH (p2, s1) ltac:(stk_eval_lt) r t H Hr Ha2 Hci1 m1 n R1 HR1)
        as (ck2 & Zerock2 & R2 & Ev2 & HR2 & Hb2 & Hl2).
      cbn [fst snd] in Ev2; rewrite Eq2 in Ev2; cbn [fst] in Ev2.
      exists (ck1 + ck2); split; [lia|]; exists R2. rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate.
      pose proof (add_clock_tr q1 _ _ NONE ck2 Ev1 ltac:(discriminate)) as Ev1'.
      autorewrite with stkc tre in Ev1'. rewrite N.add_assoc, set_clock_tr, Ev1'; cbn beta iota.
      rewrite set_clock_tr in Ev2. rewrite Ev2.
      split; [reflexivity|]. split; [exact HR2|]. split; [exact Hb2|exact Hl2]. }
  8: { (* RawCall *)
    destruct (lookup n0 (code s)) as [prog0|] eqn:El; [|injection H as <- _; exfalso; apply Hr; reflexivity].
    destruct (dest_Seq prog0) as [[p0 body]|] eqn:Ed; [|injection H as <- _; exfalso; apply Hr; reflexivity].
    destruct prog0; try discriminate Ed. injection Ed as -> ->.
    destruct (Hcode _ _ El) as [Hng Hap]. cbn [fixed_code] in Hap; apply andb_prop in Hap as [_ Hab].
    destruct (lookup_IMP_lookup_compile n0 s (Seq p0 body) c (conj El Hng)) as (m1 & n1 & Elc).
    cbn [comp] in Elc. destruct (comp m1 n1 p0) as [q0 m2] eqn:Eq0.
    destruct (comp m1 m2 body) as [qb m3] eqn:Eqb. cbn [fst FST] in Elc.
    destruct (clock s =? 0) eqn:Ec.
    - injection H as <- <-. exists 0; split; [lia|]; exists FEMPTY. rewrite N.add_0_r, set_clock_tr, set_clock_same.
      cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
      autorewrite with tre; rewrite Elc; cbn [dest_Seq]; cbn beta iota; rewrite Ec; autorewrite with tre.
      split; [reflexivity|]; split; [fin_sub Hs|]; fin_len.
    - destruct (evaluate (body, dec_clock s)) as [r1 s1] eqn:E1.
      destruct (bad_fun_return r1) eqn:Eb; [injection H as <- _; exfalso; apply Hr; reflexivity|].
      injection H as <- <-.
      destruct (IH (body, dec_clock s) ltac:(stk_eval_lt) r1 s1 E1 Hr Hab Hci m2 m1 regs0 Hs)
        as (ck & Zerock & R1 & Ev & HR & Hb & Hl).
      cbn [fst snd] in Ev; rewrite Eqb in Ev; cbn [fst] in Ev.
      exists ck; split; [lia|]; exists R1.
      cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
      rd_clk; autorewrite with tre; rewrite Elc; cbn [dest_Seq]; cbn beta iota.
      replace ((clock s + ck =? 0)) with false by (symmetry; apply N.eqb_neq; apply N.eqb_neq in Ec; lia).
      rewrite ?dec_set_clock_tr, ?dec_set_clock_tr' by (apply N.eqb_neq in Ec; exact Ec).
      rewrite Ev, Eb. split; [reflexivity|]. split; [exact HR|]. split; [exact Hb|exact Hl]. }
  4: { (* JumpLower *)
    stk_split H; try (injection H as <- _; exfalso; apply Hr; reflexivity); subst.
    3:{ injection H as <- <-. exists 0; split; [lia|]; exists regs0. rewrite N.add_0_r, set_clock_tr, set_clock_same.
        cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
        rw_reads Hs; cbn beta iota. rewrite E3; cbn beta iota.
        split; [reflexivity|]; split; [exact Hs|]; fin_len. }
    all: cbn [find_code] in E4; destruct (Hcode _ _ E4) as [Hng Hap];
      destruct (lookup_IMP_lookup_compile n2 s p c (conj E4 Hng)) as (mm1 & nn1 & Elc);
      destruct (comp mm1 nn1 p) as [q m2] eqn:Eq; cbn [fst FST] in Elc.
    - injection H as <- <-. exists 0; split; [lia|]; exists FEMPTY. rewrite N.add_0_r, set_clock_tr, set_clock_same.
      cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
      rw_reads Hs; cbn beta iota. rewrite E3. cbn [find_code]. autorewrite with tre. rewrite Elc; cbn beta iota.
      rewrite E5. autorewrite with tre.
      split; [reflexivity|]; split; [fin_sub Hs|]; fin_len.
    - injection H as <- <-.
      destruct (IH (p, dec_clock s) ltac:(stk_eval_lt) o s0 E6 Hr Hap Hci nn1 mm1 regs0 Hs)
        as (ck & Zerock & R1 & Ev & HR & Hb & Hl).
      cbn [fst snd] in Ev; rewrite Eq in Ev; cbn [fst] in Ev.
      exists ck; split; [lia|]; exists R1.
      cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
      rd_clk; rw_reads Hs; cbn beta iota. rewrite E3. cbn [find_code]. rd_clk; autorewrite with tre.
      rewrite Elc; cbn beta iota.
      replace ((clock s + ck =? 0)) with false by (symmetry; apply N.eqb_neq; apply N.eqb_neq in E5; lia).
      rewrite ?dec_set_clock_tr, ?dec_set_clock_tr' by (apply N.eqb_neq in E5; exact E5).
      rewrite Ev, E7. split; [reflexivity|]. split; [exact HR|]. split; [exact Hb|exact Hl]. }
  2: { (* If *)
    cbn [fixed_code] in Ha; apply andb_prop in Ha as [Ha1 Ha2].
    cbn [comp]. destruct (comp n m p1) as [q1 m1] eqn:Eq1. destruct (comp n m1 p2) as [q2 m2] eqn:Eq2.
    cbn [fst FST].
    stk_split H; try (injection H as <- _; exfalso; apply Hr; reflexivity).
    - destruct (IH (p1, s) ltac:(stk_eval_lt) r t H Hr Ha1 Hci m n regs0 Hs) as (ck & Zerock & R1 & Ev & HR & Hb & Hl).
      cbn [fst snd] in Ev; rewrite Eq1 in Ev; cbn [fst] in Ev.
      exists ck; split; [lia|]; exists R1. rewrite evaluate_eqn; cbn [evaluate_body]. rd_clk.
      rewrite (get_var_tr compile_rest anything c regs0 _ _ _ E Hs).
      rewrite (get_var_imm_tr compile_rest anything c regs0 _ _ _ E0 Hs). rewrite E1.
      split; [exact Ev|]. split; [exact HR|]. split; [exact Hb|exact Hl].
    - destruct (IH (p2, s) ltac:(stk_eval_lt) r t H Hr Ha2 Hci m1 n regs0 Hs) as (ck & Zerock & R1 & Ev & HR & Hb & Hl).
      cbn [fst snd] in Ev; rewrite Eq2 in Ev; cbn [fst] in Ev.
      exists ck; split; [lia|]; exists R1. rewrite evaluate_eqn; cbn [evaluate_body]. rd_clk.
      rewrite (get_var_tr compile_rest anything c regs0 _ _ _ E Hs).
      rewrite (get_var_imm_tr compile_rest anything c regs0 _ _ _ E0 Hs). rewrite E1.
      split; [exact Ev|]. split; [exact HR|]. split; [exact Hb|exact Hl]. }
  2: { (* Loop *)
    cbn [fixed_code] in Ha.
    rewrite fix_clock_evaluate in H. destruct (evaluate (p, s)) as [r1 s1] eqn:E1.
    pose proof (evaluate_clock _ _ _ _ E1) as Hc1.
    cbn [comp]. destruct (comp n m p) as [q1 m1] eqn:Eq1. cbn [fst FST].
    destruct (cont_loop r1) eqn:Ecl.
    - assert (Hr1 : r1 <> SOME Error) by (destruct r1 as [[]|]; cbn in Ecl; congruence).
      destruct (IH (p, s) ltac:(stk_eval_lt) r1 s1 E1 Hr1 Ha Hci m n regs0 Hs) as (ck1 & Zerock1 & R1 & Ev1 & HR1 & Hb1 & Hl1).
      cbn [fst snd] in Ev1; rewrite Eq1 in Ev1; cbn [fst] in Ev1.
      assert (Hnh : forall w, r1 <> SOME (Halt w)) by (intros w ->; discriminate Ecl).
      destruct (clock s1 =? 0) eqn:Ez.
      + injection H as <- <-. exists ck1; split; [lia|]; exists FEMPTY.
        rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate, Ev1; cbn beta iota.
        rewrite Ecl; autorewrite with tre; rewrite Ez. autorewrite with tre.
        split; [reflexivity|]. split; [fin_sub Hs|]. fin_len.
      + assert (Hci1 : CI s1) by (apply (CI_step p s s1 r1 E1 Hci Hb1 (Hl1 Hnh))).
        destruct (IH (STOP (Loop p), dec_clock s1) ltac:(stk_eval_lt) r t H Hr Ha
                    (CI_dec_clock s1 Hci1)
                    m n R1 HR1) as (ck2 & Zerock2 & R2 & Ev2 & HR2 & Hb2 & Hl2).
        cbn [fst snd] in Ev2. unfold stackSem.STOP in Ev2 |- *. cbn [comp] in Ev2. rewrite Eq1 in Ev2. cbn [fst] in Ev2.
        exists (ck1 + ck2); split; [lia|]; exists R2. rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate.
        pose proof (add_clock_tr q1 _ _ r1 ck2 Ev1 ltac:(intros ->; discriminate Ecl)) as Ev1'.
        autorewrite with stkc tre in Ev1'. rewrite N.add_assoc, set_clock_tr, Ev1'; cbn beta iota.
        rewrite Ecl. autorewrite with tre. rewrite clock_set_clock.
        replace ((clock s1 + ck2 =? 0)) with false by (symmetry; apply N.eqb_neq; apply N.eqb_neq in Ez; lia).
        unfold stackSem.STOP. rewrite (dec_set_clock_tr' R1 s1 ck2) by (apply N.eqb_neq in Ez; exact Ez).
        rewrite Ev2. split; [reflexivity|]. split; [exact HR2|]. split; [exact Hb2|exact Hl2].
    - injection H as <- <-.
      assert (Hr1 : r1 <> SOME Error) by (intros ->; apply Hr; reflexivity).
      destruct (IH (p, s) ltac:(stk_eval_lt) r1 s1 E1 Hr1 Ha Hci m n regs0 Hs) as (ck1 & Zerock1 & R1 & Ev1 & HR1 & Hb1 & Hl1).
      cbn [fst snd] in Ev1; rewrite Eq1 in Ev1; cbn [fst] in Ev1.
      exists ck1; split; [lia|]; exists R1. rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate, Ev1; cbn beta iota.
      rewrite Ecl. split; [reflexivity|]. split; [exact HR1|]. split; [exact Hb1|].
      intros Hh; apply Hl1; intros w ->; apply (Hh w); reflexivity. }
  2: { discriminate Ha. }
  2: { (* StoreConsts *)
    rename n0 into t1, n1 into t2.
    unfold is_true in Hua; rewrite Hua in H; cbn [negb andb] in H.
    destruct (use_store s) eqn:Eus; cbn [negb] in H; [|injection H as <- _; exfalso; apply Hr; reflexivity].
    destruct o as [loc|].
    - discriminate Ha.
    - cbn [IS_SOME check_store_consts_opt negb] in H.
      destruct (store_const_sem_tr t1 t2 s t r regs0 H Hr Hs Hua) as (R' & E & HR & Hst & Hbm & Hdb).
      exists 0; split; [lia|]; exists R'. rewrite N.add_0_r, set_clock_tr, set_clock_same.
      cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body]. autorewrite with tre.
      cbn [negb andb IS_SOME check_store_consts_opt]. rewrite E.
      split; [reflexivity|]. split; [exact HR|]. unfold LBD, LST in *; rewrite Hst, Hbm, Hdb.
      split; [exact Hlbd|intros _; exact Hlst]. }
  2: { (* Install *)
    stk_split H; try (injection H as <- _; exfalso; apply Hr; reflexivity). subst.
    injection H as <- <-.
    unfold is_true in Hust; rewrite Hust in E11.
    apply andb_prop in E17 as [E17 E17c]; apply andb_prop in E17 as [E17a E17b].
    apply bool_decide_spec in E17a, E17b, E17c. subst l3 l2.
    exists 0; split; [lia|]; exists (DRESTRICT regs0 (ffi_save_regs s) |+ (n0, Loc n5 0)).
    rewrite N.add_0_r, set_clock_tr, set_clock_same.
    cbn [comp fst FST]; rewrite evaluate_eqn; cbn [evaluate_body].
    rw_reads Hs; cbn beta iota. autorewrite with tre.
    cbn beta; rewrite E7; cbn [PAIR_MAP combin.I MAP]. rewrite E9. rewrite E11.
    rewrite Hcomp in E13; cbn beta in E13; cbn [MAP] in E13. cbn [fst snd combin.I MAP]. rewrite E13.
    cbn [prog_comp]. unfold shift_seq in *; cbn beta in *; cbn [PAIR_MAP combin.I FST fst] in *.
    rewrite (proj2 (bool_decide_spec (l1 = l1)) eq_refl), (proj2 (bool_decide_spec (l0 = l0)) eq_refl).
    rewrite (proj2 (bool_decide_spec (fst (compile_oracle s (0 + 1)) = c1)) E17c). cbn [andb].
    split.
    { f_equal. apply state_ext; unfold tr, frame; stk_fields; try reflexivity.
      exact (compile_union_code (code s) ((n5, p4) :: l4)). }
    split; [fin_sub Hs|].
    destruct (buffer_flush_eq _ _ _ _ _ E11) as (Hd & Hb1 & Hb2).
    unfold LBD, LST in *; stk_fields. rewrite Hb1, Hb2, Hd. split; [|intros _; exact Hlst].
    rewrite !LENGTH_length, length_app, Nat2N.inj_add in *. cbn [length] in *. lia. }
  1: { (* Call *)
    rename o into ret, s0 into dest, o0 into h.
    destruct ret as [[ret_handler [lr [l1 l2]]]|].
    2:{ (* tail call *)
      destruct (find_code dest (regs s) (code s)) as [prog0|] eqn:Ef;
        [|injection H as <- _; exfalso; apply Hr; reflexivity].
      destruct (bool_decide (h = NONE)) eqn:Eh; cbn [negb] in H; [|injection H as <- _; exfalso; apply Hr; reflexivity].
      apply bool_decide_spec in Eh; subst h.
      destruct (find_code_IMP_lookup dest (regs s) (code s) prog0 Ef) as (k & Ek & Efk).
      destruct (Hcode _ _ Ek) as [Hng Hap].
      destruct (lookup_IMP_lookup_compile k s prog0 c (conj Ek Hng)) as (m1 & n1 & Elc).
      assert (Ef' : find_code dest regs0 (fromAList (compile c (toAList (code s)))) = SOME (FST (comp m1 n1 prog0))).
      { apply (find_code_regs_SUBMAP (regs s) regs0). split; [exact Hs|]. rewrite Efk; exact Elc. }
      destruct (comp m1 n1 prog0) as [q mq] eqn:Eq. cbn [fst FST] in Ef'.
      cbn [comp fst FST].
      destruct (clock s =? 0) eqn:Ec.
      - injection H as <- <-. exists 0; split; [lia|]; exists FEMPTY. rewrite N.add_0_r, set_clock_tr, set_clock_same.
        rewrite evaluate_eqn; cbn [evaluate_body]. autorewrite with tre. rewrite Ef'; cbn beta iota.
        rewrite (proj2 (bool_decide_spec (@NONE (prog a * (N * N)) = NONE)) eq_refl); cbn [negb].
        rewrite Ec. autorewrite with tre. split; [reflexivity|]. split; [fin_sub Hs|]. fin_len.
      - rewrite fix_clock_evaluate in H. destruct (evaluate (prog0, dec_clock s)) as [r1 s1] eqn:E1.
        destruct (bad_fun_return r1) eqn:Eb; [injection H as <- _; exfalso; apply Hr; reflexivity|].
        injection H as <- <-.
        destruct (IH (prog0, dec_clock s) ltac:(stk_eval_lt) r1 s1 E1 Hr Hap (CI_dec_clock s Hci) n1 m1 regs0 Hs)
          as (ck & Zerock & R1 & Ev & HR & Hb & Hl).
        cbn [fst snd] in Ev; rewrite Eq in Ev; cbn [fst] in Ev.
        exists ck; split; [lia|]; exists R1. rewrite evaluate_eqn; cbn [evaluate_body]. rd_clk. autorewrite with tre.
        rewrite Ef'; cbn beta iota.
        rewrite (proj2 (bool_decide_spec (@NONE (prog a * (N * N)) = NONE)) eq_refl); cbn [negb].
        replace ((clock s + ck =? 0)) with false by (symmetry; apply N.eqb_neq; apply N.eqb_neq in Ec; lia).
        rewrite ?dec_set_clock_tr, ?dec_set_clock_tr' by (apply N.eqb_neq in Ec; exact Ec).
        rewrite fix_clock_evaluate, Ev, Eb.
        split; [reflexivity|]. split; [exact HR|]. split; [exact Hb|exact Hl]. }
    (* returning call *)
    cbn [fixed_code] in Ha; apply andb_prop in Ha as [Har Hah].
    destruct (find_code dest (regs s \\ lr) (code s)) as [prog0|] eqn:Ef;
      [|injection H as <- _; exfalso; apply Hr; reflexivity].
    destruct (find_code_IMP_lookup dest (regs s \\ lr) (code s) prog0 Ef) as (k & Ek & Efk).
    destruct (Hcode _ _ Ek) as [Hng Hap].
    destruct (lookup_IMP_lookup_compile k s prog0 c (conj Ek Hng)) as (mc & nc & Elc).
    assert (Ef' : find_code dest (regs0 \\ lr) (fromAList (compile c (toAList (code s)))) =
                  SOME (FST (comp mc nc prog0))).
    { apply (find_code_regs_SUBMAP (regs s \\ lr) (regs0 \\ lr)). split; [apply SUBMAP_DOMSUB_both, Hs|].
      rewrite Efk; exact Elc. }
    destruct (comp mc nc prog0) as [q mq] eqn:Eq. cbn [fst FST] in Ef'.
    cbn [comp]. destruct (comp n m ret_handler) as [q1 m1] eqn:Eq1.
    assert (Hcomp_h : exists hq m2, (match h with
            | SOME (p2, (k1, k2)) => let '(q2, m0) := comp n m1 p2 in (Call (SOME (q1, (lr, (l1, l2)))) dest (SOME (q2, (k1, k2))), m0)
            | NONE => (Call (SOME (q1, (lr, (l1, l2)))) dest NONE, m1) end) = (Call (SOME (q1, (lr, (l1, l2)))) dest hq, m2) /\
            match h with NONE => hq = NONE | SOME (p2, (k1, k2)) => hq = SOME (FST (comp n m1 p2), (k1, k2)) end).
    { destruct h as [[p2 [k1 k2]]|]; [destruct (comp n m1 p2) as [q2 m2] eqn:Eq2; eexists _, _; split; reflexivity|].
      eexists _, _; split; reflexivity. }
    destruct Hcomp_h as (hq & m2 & Ecomp & Ehq). rewrite Ecomp; cbn [fst FST].
    destruct (clock s =? 0) eqn:Ec.
    { injection H as <- <-. exists 0; split; [lia|]; exists FEMPTY. rewrite N.add_0_r, set_clock_tr, set_clock_same.
      rewrite evaluate_eqn; cbn [evaluate_body]. autorewrite with tre. rewrite Ef'; cbn beta iota.
      rewrite Ec. autorewrite with tre. split; [reflexivity|]. split; [fin_sub Hs|]. fin_len. }
    rewrite fix_clock_evaluate in H.
    destruct (evaluate (prog0, dec_clock (set_var lr (Loc l1 l2) s))) as [r1 s2] eqn:E1.
    pose proof (evaluate_clock _ _ _ _ E1) as Hc1.
    assert (Hsv : regs (dec_clock (set_var lr (Loc l1 l2) s)) ⊑ regs0 |+ (lr, Loc l1 l2))
      by (cbn [regs dec_clock set_clock set_var set_regs]; apply SUBMAP_FUPDATE_both, Hs).
    pose proof (CI_dec_clock _ (CI_set_var s lr (Loc l1 l2) Hci)) as Hci0.
    destruct r1 as [r1|]; [|injection H as <- _; exfalso; apply Hr; reflexivity].
    assert (Hr1 : SOME r1 <> SOME Error)
      by (destruct r1; try discriminate; injection H as <- _; exfalso; apply Hr; reflexivity).
    destruct (IH (prog0, dec_clock (set_var lr (Loc l1 l2) s)) ltac:(stk_eval_lt) (SOME r1) s2 E1 Hr1 Hap Hci0
                 nc mc (regs0 |+ (lr, Loc l1 l2)) Hsv) as (ck1 & Zerock1 & R1 & Ev1 & HR1 & Hb1 & Hl1).
    cbn [fst snd] in Ev1; rewrite Eq in Ev1; cbn [fst] in Ev1.
    Local Ltac call_pre Ef' Ec ck :=
      rewrite evaluate_eqn; cbn [evaluate_body]; rd_clk; autorewrite with tre; rewrite Ef'; cbn beta iota;
      replace ((clock _ + ck =? 0)) with false by (symmetry; apply N.eqb_neq; apply N.eqb_neq in Ec; lia);
      rewrite fix_clock_evaluate;
      rewrite ?dec_set_var_clock_tr, ?dec_set_var_clock_tr' by (apply N.eqb_neq in Ec; exact Ec).
    Local Ltac pass_through Ev1 Ef' Ec ck1 R1 HR1 Hb1 Hl1 :=
      exists ck1; split; [lia|]; exists R1; call_pre Ef' Ec ck1; rewrite Ev1; cbn beta iota;
      (split; [reflexivity|]); (split; [exact HR1|]); (split; [exact Hb1|exact Hl1]).
    Local Ltac compose_clk Ev1 ck2 :=
      let Ev1' := fresh "Ev1'" in
      pose proof (add_clock_tr _ _ _ _ ck2 Ev1 ltac:(discriminate)) as Ev1';
      rewrite ?clock_set_clock, ?set_clock_set_clock, ?clock_tr in Ev1';
      rewrite N.add_assoc, Ev1'; cbn beta iota.
    destruct r1 as [x|x|bn|bn|w| |f| ]; try (exfalso; apply Hr1; reflexivity);
      try (cbn beta iota in H; injection H as <- _; exfalso; apply Hr; reflexivity).
    - (* Result *)
      cbn beta iota in H.
      destruct (negb (bool_decide (x = Loc l1 l2))) eqn:Ex; [injection H as <- _; exfalso; apply Hr; reflexivity|].
      assert (Hci2 : CI s2) by (apply (CI_step _ _ s2 _ E1 Hci0 Hb1), Hl1; intros w0; discriminate).
      destruct (IH (ret_handler, s2) ltac:(stk_eval_lt) r t H Hr Har Hci2 m n R1 HR1)
        as (ck2 & Zerock2 & R2 & Ev2 & HR2 & Hb2 & Hl2).
      cbn [fst snd] in Ev2; rewrite Eq1 in Ev2; cbn [fst] in Ev2.
      exists (ck1 + ck2); split; [lia|]; exists R2. call_pre Ef' Ec (ck1 + ck2). compose_clk Ev1 ck2.
      rewrite Ex; rewrite Ev2.
      split; [reflexivity|]. split; [exact HR2|]. split; [exact Hb2|exact Hl2].
    - (* Exception *)
      cbn beta iota in H. destruct h as [[hp [k1 k2]]|]; subst hq.
      + destruct (negb (bool_decide (x = Loc k1 k2))) eqn:Ex; [injection H as <- _; exfalso; apply Hr; reflexivity|].
        assert (Hci2 : CI s2) by (apply (CI_step _ _ s2 _ E1 Hci0 Hb1), Hl1; intros w0; discriminate).
        destruct (IH (hp, s2) ltac:(stk_eval_lt) r t H Hr Hah Hci2 m1 n R1 HR1)
          as (ck2 & Zerock2 & R2 & Ev2 & HR2 & Hb2 & Hl2).
        cbn [fst snd] in Ev2.
        exists (ck1 + ck2); split; [lia|]; exists R2. call_pre Ef' Ec (ck1 + ck2). compose_clk Ev1 ck2.
        rewrite Ex; rewrite Ev2.
        split; [reflexivity|]. split; [exact HR2|]. split; [exact Hb2|exact Hl2].
      + injection H as <- <-. pass_through Ev1 Ef' Ec ck1 R1 HR1 Hb1 Hl1.
    - injection H as <- <-. pass_through Ev1 Ef' Ec ck1 R1 HR1 Hb1 Hl1.
    - injection H as <- <-. pass_through Ev1 Ef' Ec ck1 R1 HR1 Hb1 Hl1.
    - injection H as <- <-. pass_through Ev1 Ef' Ec ck1 R1 HR1 Hb1 Hl1. }
Qed.

Theorem alloc_start s k start r u :
 CI s -> evaluate (Call NONE (inl start) NONE, set_clock k s) = (r,u) ->
 r <> SOME Error ->
 exists v, evaluate (Call NONE (inl start) NONE, set_clock k (TR (regs s) s)) = (r,v) /\
    ffi v = ffi u.
Proof.
 intros Hi Ev Hr.
 destruct (comp_correct_gen (_,_) _ _ Ev Hr eq_refl (CI_set_clock _ _ Hi) 0 0 (regs s)
      ltac:(apply SUBMAP_REFL)) as (j & -> & R & E & _).
 rewrite N.add_0_r, set_clock_tr, set_clock_same in E.
 exists (TR R u). split; [rewrite set_clock_tr;exact E|reflexivity].
Qed.
End CC.
