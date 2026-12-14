From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.finite_maps Require sptree.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend Require stack_remove.
From Galette.cakeml.semantics Require ast.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.

Lemma LENGTH_cons_N {A} (x : A) l : LENGTH (x :: l) = SUC (LENGTH l).
Proof. rewrite !LENGTH_length; cbn [length]; lia. Qed.

Section WordList.
Context {a : N} {B : Type}.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "word_list_exists_thm" *)
Theorem word_list_exists_thm : forall (ad : word a) n,
  (@word_list_exists a B ad 0 = emp) /\
  (@word_list_exists a B ad (SUC n) =
     SEP_EXISTS (fun w => STAR (one (ad, w)) (word_list_exists (ad + bytes_in_word)%w n))).
Proof.
  intros ad n; split; apply functional_extensionality; intros s; apply propositional_extensionality;
    unfold word_list_exists; rewrite !SEP_EXISTS_THM.
  - split.
    + intros [xs Hs]. apply (proj2 (cond_STAR _ _ _)) in Hs as [Hl Hw].
      destruct xs; [exact Hw|rewrite LENGTH_cons_N in Hl; lia].
    + intros He. exists []. apply (proj2 (cond_STAR _ _ _)); split; [reflexivity|exact He].
  - split.
    + intros [xs Hs]. apply (proj2 (cond_STAR _ _ _)) in Hs as [Hl Hw].
      destruct xs as [|w ys]; [cbn in Hl; lia|].
      exists w. cbn [word_list] in Hw. apply STAR_alt in Hw as (u & Hu & Ho & Hy).
      apply STAR_alt; exists u; split; [exact Hu|split; [exact Ho|]].
      apply SEP_EXISTS_THM; exists ys. apply (proj2 (cond_STAR _ _ _)); split; [|exact Hy].
      rewrite LENGTH_cons_N in Hl; lia.
    + intros [w Hs]. apply STAR_alt in Hs as (u & Hu & Ho & Hy).
      apply SEP_EXISTS_THM in Hy as [ys Hy]. apply (proj2 (cond_STAR _ _ _)) in Hy as [Hl Hy].
      exists (w :: ys). apply (proj2 (cond_STAR _ _ _)); split; [rewrite LENGTH_cons_N; lia|].
      cbn [word_list]; apply STAR_alt; exists u; auto.
Qed.

Lemma STAR_emp_l (p : (word a * B -> Prop) -> Prop) : STAR emp p = p.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
  (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (@SEP_CLAUSES _ unit _ (fun _ => p) p p p True True tt))))))))))))))))))). Qed.

Lemma STAR_SEP_EXISTS_l {C} `{Inhabited C} (f : C -> (word a * B -> Prop) -> Prop) q :
  STAR (SEP_EXISTS (fun v => f v)) q = SEP_EXISTS (fun v => STAR (f v) q).
Proof. exact (proj1 (@SEP_CLAUSES _ C _ f q q q True True (@inhabitant C _))). Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "word_list_exists_ADD" *)
Theorem word_list_exists_ADD `{Inhabited B} : forall m n (ad : word a),
  @word_list_exists a B ad (m + n) =
  STAR (word_list_exists ad m) (word_list_exists (ad + bytes_in_word * n2w m)%w n).
Proof.
  intros m; induction m as [|m IH] using N.peano_ind; intros n ad.
  - rewrite (proj1 (word_list_exists_thm ad 0)), STAR_emp_l, N.add_0_l.
    f_equal; word_ring.
  - replace (N.succ m + n) with (SUC (m + n)) by lia.
    rewrite (proj2 (word_list_exists_thm ad (m + n))), (proj2 (word_list_exists_thm ad m)).
    rewrite STAR_SEP_EXISTS_l. f_equal; apply functional_extensionality; intros w.
    rewrite IH, STAR_ASSOC. do 2 f_equal. rewrite <- N.add_1_r, <- word_add_n2w. word_ring.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "word_list_APPEND" *)
Theorem word_list_APPEND : forall (xs ys : list B) (ad : word a),
  word_list ad (xs ++ ys) =
  STAR (word_list ad xs) (word_list (ad + bytes_in_word * n2w (LENGTH xs))%w ys).
Proof.
  intros xs; induction xs as [|x xs IH]; intros ys ad; cbn [app word_list].
  - rewrite STAR_emp_l. f_equal; cbn; word_ring.
  - rewrite IH, STAR_ASSOC. do 2 f_equal. rewrite LENGTH_cons_N. rewrite <- N.add_1_r, <- word_add_n2w. word_ring.
Qed.

End WordList.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "LESS_LENGTH_IMP_APPEND" *)
Theorem LESS_LENGTH_IMP_APPEND : forall {A} (xs : list A) n,
  n < LENGTH xs -> exists ys zs, xs = ys ++ zs /\ LENGTH ys = n.
Proof.
  intros A xs; induction xs as [|x xs IH]; intros n Hn; [cbn in Hn; lia|].
  rewrite LENGTH_cons_N in Hn. destruct (N.eq_dec n 0) as [->|Hn0].
  - exists [], (x :: xs); split; reflexivity.
  - destruct (IH (n - 1) ltac:(lia)) as (ys & zs & -> & Hl).
    exists (x :: ys), zs; split; [reflexivity|rewrite LENGTH_cons_N; lia].
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "call_FFI_LENGTH" *)
Theorem call_FFI_LENGTH : forall {ffi} (s : ffi_state ffi) i conf xs n ys,
  call_FFI s i conf xs = FFI_return n ys -> LENGTH ys = LENGTH xs.
Proof.
  intros ffi s i conf xs n ys H; unfold call_FFI in H.
  destruct (negb _); [|injection H as _ <-; reflexivity].
  destruct (ffi_state_oracle s i _ conf xs) as [f' b'|o]; [|discriminate H].
  destruct (LENGTH b' =? LENGTH xs) eqn:E; [|discriminate H].
  injection H as _ <-. apply N.eqb_eq, E.
Qed.

Section StateLemmas.
Context {a : N} {c ffi_t : Type}.
Implicit Types s : state a c ffi_t.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "with_same_clock" *)
Theorem with_same_clock : forall x : state a c ffi_t, set_clock (clock x) x = x.
Proof. intros []; reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "set_var_set_var" *)
Theorem set_var_set_var : forall x (y z : word_loc a) (w : state a c ffi_t), set_var x y (set_var x z w) = set_var x y w.
Proof.
  intros x y z w; unfold set_var.
  transitivity (set_regs ((regs w |+ (x, z)) |+ (x, y)) w); [reflexivity|]. f_equal.
  apply fmap_ext; intros k. rewrite !FLOOKUP_UPDATE. destruct (decide (x = k)); reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "get_var_set_var_same" *)
Theorem get_var_set_var_same : forall x (y : word_loc a) (z : state a c ffi_t), get_var x (set_var x y z) = SOME y.
Proof. intros; unfold get_var, set_var; cbn [regs set_regs]; rewrite FLOOKUP_UPDATE; destruct (decide (x = x)); congruence. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "get_var_set_var" *)
Theorem get_var_set_var : forall x x' (y : word_loc a) (z : state a c ffi_t),
  get_var x (set_var x' y z) = if decide (x = x') then SOME y else get_var x z.
Proof.
  intros; unfold get_var, set_var; cbn [regs set_regs]; rewrite FLOOKUP_UPDATE.
  destruct (decide (x' = x)), (decide (x = x')); congruence.
Qed.

End StateLemmas.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "word_offset_eq" *)
Theorem word_offset_eq : forall {a : N} n, @stack_remove.word_offset a n = (bytes_in_word * n2w n)%w.
Proof. intros a n; unfold stack_remove.word_offset, bytes_in_word. rewrite word_mul_n2w; reflexivity. Qed.

Section Defs.
Context {a : N} {c ffi_t : Type}.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "memory_def" *)
Definition memory {K V : Type} (m : K -> V) (dm : K -> Prop) : (K * V -> Prop) -> Prop :=
  fun s => s = fun2set (m, dm).

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "word_list_rev_def" *)
Fixpoint word_list_rev {B} (ad : word a) (xs : list B) : (word a * B -> Prop) -> Prop :=
  match xs with
  | [] => emp
  | x :: xs => STAR (one ((ad - bytes_in_word)%w, x)) (word_list_rev (ad - bytes_in_word)%w xs)
  end.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "word_store_def" *)
Definition word_store (base : word a) (store0 : fmap store_name (word_loc a))
    : (word a * word_loc a -> Prop) -> Prop :=
  word_list_rev base
    (MAP (fun name => match FLOOKUP store0 name with NONE => Word (n2w 0) | SOME x => x end)
         stack_remove.store_list).

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "code_rel_def" *)
Definition code_rel (jump : bool) (off : word a * word a) (k : N) (code1 code2 : spt (prog a)) : Prop :=
  (forall n prog0, lookup n code1 = SOME prog0 ->
     reg_bound prog0 k /\ lookup n code2 = SOME (stack_remove.comp jump off k prog0)) /\
  domain code2 = (domain code1 UNION (0 INSERT (1 INSERT (2 INSERT {})))).

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "is_SOME_Word_def" *)
Definition is_SOME_Word (x : option (word_loc a)) : bool :=
  match x with SOME (Word w) => true | _ => false end.

(** HOL leaves [the_SOME_Word] unspecified on other arguments. *)
(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "the_SOME_Word_def" *)
Definition the_SOME_Word (x : option (word_loc a)) : word a :=
  match x with SOME (Word w) => w | _ => ARB end.

End Defs.

Section StateRel.
Context {a : N} {c ffi_t : Type}.

(** HOL's separation-logic product [*] associates to the left. *)
(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_def" *)
Definition state_rel (jump : bool) (off : word a * word a) (k : N) (s1 s2 : state a c ffi_t) : Prop :=
  use_stack s1 /\ use_store s1 /\
  ~ use_stack s2 /\ ~ use_store s2 /\
  ~ use_alloc s2 /\ ~ use_alloc s1 /\
  be s2 = be s1 /\
  gc_fun s2 = gc_fun s1 /\
  clock s2 = clock s1 /\
  ffi s2 = ffi s1 /\
  ffi_save_regs s2 = ffi_save_regs s1 /\
  fp_regs s2 = fp_regs s1 /\
  code_buffer s2 = code_buffer s1 /\
  sh_mdomain s2 = sh_mdomain s1 /\
  compile s1 = (fun c0 p => compile s2 c0 (MAP (stack_remove.prog_comp jump off k) p)) /\
  compile_oracle s2 =
    (fun n => (I ## (MAP (stack_remove.prog_comp jump off k) ## I)) (compile_oracle s1 n)) /\
  (forall n i p, MEM (i, p) (FST (SND (compile_oracle s1 n))) ->
     reg_bound p k /\ stack_num_stubs <= i + 1) /\
  good_dimindex a /\
  (forall n, n < k -> FLOOKUP (regs s2) n = FLOOKUP (regs s1) n) /\
  code_rel jump off k (code s1) (code s2) /\
  lookup stack_remove.stack_err_lab (code s2) = SOME (stack_remove.halt_inst (n2w 2)) /\
  FLOOKUP (regs s2) (k + 2) = FLOOKUP (store s1) CurrHeap /\
  (k INSERT (k + 1 INSERT (k + 2 INSERT {}))) SUBSET ffi_save_regs s2 /\
  is_SOME_Word (FLOOKUP (store s1) BitmapBase) /\
  stack_space s1 <= LENGTH (stack s1) /\
  let bp := (the_SOME_Word (FLOOKUP (store s1) BitmapBase) << word_shift a)%w in
  let all_bitmaps := bitmaps s1 ++ wordSem.buffer_buffer (data_buffer s1) in
  wordSem.position (data_buffer s1) = (bp + bytes_in_word * n2w (LENGTH (bitmaps s1)))%w /\
  match FLOOKUP (regs s2) (k + 1) with
  | SOME (Word base) =>
      dimindex a DIV 8 * stack_remove.max_stack_alloc <= w2n base /\
      w2n base + w2n (bytes_in_word : word a) * LENGTH (stack s1) < dimword a /\
      FLOOKUP (regs s2) k = SOME (Word (base + bytes_in_word * n2w (stack_space s1))%w) /\
      STAR (STAR (STAR (STAR (memory (stackSem.memory s1) (mdomain s1))
                             (word_list bp (MAP Word all_bitmaps)))
                       (word_list_exists (bp + bytes_in_word * n2w (LENGTH all_bitmaps))%w
                                         (wordSem.space_left (data_buffer s1))))
                 (word_store base (store s1)))
           (word_list base (stack s1))
        (fun2set (stackSem.memory s2, mdomain s2))
  | _ => False
  end.

End StateRel.

Section StateRelLemmas.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_get_var" *)
Theorem state_rel_get_var : forall jump off k s t n,
  state_rel jump off k s t /\ n < k -> get_var n s = get_var n t.
Proof.
  intros jump off k s t n [H Hn]. unfold state_rel in H. destruct_ands.
  unfold get_var. symmetry; auto.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_with_clock" *)
Theorem state_rel_with_clock : forall jump off k s t1 c0,
  state_rel jump off k s t1 -> state_rel jump off k (set_clock c0 s) (set_clock c0 t1).
Proof. intros jump off k s t1 c0 H. unfold state_rel in *; cbn [set_clock] in *; stk_fields. tauto. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_IMP" *)
Theorem state_rel_IMP : forall jump off k s t1,
  state_rel jump off k s t1 -> state_rel jump off k (dec_clock s) (dec_clock t1).
Proof.
  intros jump off k s t1 H. unfold dec_clock.
  replace (clock t1) with (clock s) by (unfold state_rel in H; destruct_ands; congruence).
  apply state_rel_with_clock, H.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_const" *)
Theorem state_rel_const : forall jump off k s t,
  state_rel jump off k s t ->
  code_buffer t = code_buffer s /\
  sh_mdomain t = sh_mdomain s /\
  ~ use_stack t /\ use_stack s /\ ffi t = ffi s /\
  compile_oracle t = (fun n => (I ## (MAP (stack_remove.prog_comp jump off k) ## I)) (compile_oracle s n)) /\
  compile s = (fun c0 p => compile t c0 (MAP (stack_remove.prog_comp jump off k) p)).
Proof. intros jump off k s t H; unfold state_rel in H; destruct_ands; tauto. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "find_code_lemma" *)
Theorem find_code_lemma : forall jump off k s t1 dest x,
  state_rel jump off k s t1 /\
  match dest with inl _ => True | inr i => i < k end /\
  find_code dest (regs s) (code s) = SOME x ->
  find_code dest (regs t1) (code t1) = SOME (stack_remove.comp jump off k x) /\ reg_bound x k.
Proof.
  intros jump off k s t1 dest x (H & Hd & Hf). unfold state_rel in H; destruct_ands.
  match goal with H0 : code_rel _ _ _ _ _ |- _ => destruct H0 as [Hcr _] end.
  destruct dest as [l|r]; cbn [find_code] in Hf |- *.
  - destruct (Hcr _ _ Hf) as [Hb Hl]; split; assumption.
  - match goal with Hr : forall n, n < k -> _ |- _ => rewrite (Hr r Hd) end.
    destruct (FLOOKUP (regs s) r) as [[w|l n0]|]; try discriminate Hf.
    destruct (n0 =? 0); [|discriminate Hf].
    destruct (Hcr _ _ Hf) as [Hb Hl]; split; assumption.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "find_code_lemma2" *)
Theorem find_code_lemma2 : forall jump off k s t1 dest x x1,
  state_rel jump off k s t1 /\
  match dest with inl _ => True | inr i => i < k end /\
  find_code dest (regs s \\ x1) (code s) = SOME x ->
  find_code dest (regs t1 \\ x1) (code t1) = SOME (stack_remove.comp jump off k x) /\ reg_bound x k.
Proof.
  intros jump off k s t1 dest x x1 (H & Hd & Hf). unfold state_rel in H; destruct_ands.
  match goal with H0 : code_rel _ _ _ _ _ |- _ => destruct H0 as [Hcr _] end.
  destruct dest as [l|r]; cbn [find_code] in Hf |- *.
  - destruct (Hcr _ _ Hf) as [Hb Hl]; split; assumption.
  - rewrite DOMSUB_FLOOKUP_THM in Hf |- *.
    match goal with Hr : forall n, n < k -> _ |- _ => rewrite (Hr r Hd) end.
    destruct (decide (x1 = r)); [discriminate Hf|].
    destruct (FLOOKUP (regs s) r) as [[w|l n0]|]; try discriminate Hf.
    destruct (n0 =? 0); [|discriminate Hf].
    destruct (Hcr _ _ Hf) as [Hb Hl]; split; assumption.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_set_var" *)
Theorem state_rel_set_var : forall jump off k s t1 v x,
  state_rel jump off k s t1 /\ v < k ->
  state_rel jump off k (set_var v x s) (set_var v x t1).
Proof.
  intros jump off k s t1 v x [H Hv]. unfold state_rel, set_var in *; stk_fields.
  rewrite !(FLOOKUP_UPDATE (regs t1)).
  destruct (decide (v = k + 2)) as [|_]; [lia|].
  destruct (decide (v = k + 1)) as [|_]; [lia|].
  destruct (decide (v = k)) as [|_]; [lia|].
  destruct_ands. repeat (split; [assumption|]).
  split; [intros n Hn; rewrite !FLOOKUP_UPDATE; destruct (decide (v = n)); auto|].
  repeat (split; [assumption|]). assumption.
Qed.

End StateRelLemmas.

Section MemLemmas.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "memory_fun2set_IMP_read" *)
Theorem memory_fun2set_IMP_read : forall {K V : Type} (m m1 : K -> V) d d1 p ad,
  STAR (memory m d) p (fun2set (m1, d1)) /\ ad IN d -> ad IN d1 /\ m1 ad = m ad.
Proof.
  intros K V m m1 d d1 p ad [H Hd]. apply STAR_alt in H as (u & Hu & Hm & _).
  unfold memory in Hm; subst u.
  assert (Hin : fun2set (m, d) (ad, m ad)) by (apply fun2set_thm; split; [reflexivity|exact Hd]).
  apply Hu in Hin. apply fun2set_thm in Hin as [E Hd1]. split; [exact Hd1|exact E].
Qed.

Lemma state_rel_STAR jump off k s t :
  state_rel jump off k s t ->
  exists base p, FLOOKUP (regs t) (k + 1) = SOME (Word base) /\
    STAR (memory (stackSem.memory s) (mdomain s)) p (fun2set (stackSem.memory t, mdomain t)).
Proof.
  intros H; unfold state_rel in H; destruct_ands. cbv zeta in *.
  destruct (FLOOKUP (regs t) (k + 1)) as [[base|]|] eqn:E; try contradiction.
  destruct_ands. eexists base, _; split; [reflexivity|].
  rewrite <- !STAR_ASSOC in *. eassumption.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_read" *)
Theorem state_rel_read : forall jump off k s t ad,
  state_rel jump off k s t /\ ad IN mdomain s ->
  ad IN mdomain t /\ stackSem.memory t ad = stackSem.memory s ad.
Proof.
  intros jump off k s t ad [H Hd]. destruct (state_rel_STAR _ _ _ _ _ H) as (base & p & _ & Hs).
  exact (memory_fun2set_IMP_read _ _ _ _ _ _ (conj Hs Hd)).
Qed.

Lemma state_rel_be jump off k s t : state_rel jump off k s t -> be t = be s.
Proof. intros H; unfold state_rel in H; destruct_ands; assumption. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "mem_load_32_IMP" *)
Theorem mem_load_32_IMP : forall jump off k s t ad x,
  state_rel jump off k s t /\
  wordSem.mem_load_32 (stackSem.memory s) (mdomain s) (be s) ad = SOME x ->
  wordSem.mem_load_32 (stackSem.memory t) (mdomain t) (be t) ad = SOME x.
Proof.
  intros jump off k s t ad x [H E]. rewrite (state_rel_be _ _ _ _ _ H).
  unfold wordSem.mem_load_32 in *. destruct (aligned 2 ad); [|discriminate E].
  destruct (stackSem.memory s (byte_align ad)) as [v|l1 l2] eqn:Em; [|cbn in E; discriminate E].
  destruct (classical_dec (byte_align ad IN mdomain s)) as [Hd|]; [|discriminate E].
  destruct (state_rel_read _ _ _ _ _ _ (conj H Hd)) as [Hd' Et]. rewrite Et, Em.
  destruct (classical_dec _); [exact E|contradiction].
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "mem_load_byte_aux_IMP" *)
Theorem mem_load_byte_aux_IMP : forall jump off k s t ad x,
  state_rel jump off k s t /\
  wordSem.mem_load_byte_aux (stackSem.memory s) (mdomain s) (be s) ad = SOME x ->
  wordSem.mem_load_byte_aux (stackSem.memory t) (mdomain t) (be t) ad = SOME x.
Proof.
  intros jump off k s t ad x [H E]. rewrite (state_rel_be _ _ _ _ _ H).
  unfold wordSem.mem_load_byte_aux in *.
  destruct (stackSem.memory s (byte_align ad)) as [v|l1 l2] eqn:Em; [|cbn in E; discriminate E].
  destruct (classical_dec (byte_align ad IN mdomain s)) as [Hd|]; [|discriminate E].
  destruct (state_rel_read _ _ _ _ _ _ (conj H Hd)) as [Hd' Et]. rewrite Et, Em.
  destruct (classical_dec _); [exact E|contradiction].
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "read_bytearray_IMP_read_bytearray" *)
Theorem read_bytearray_IMP_read_bytearray : forall jump off n ad k s t x,
  state_rel jump off k s t /\
  read_bytearray ad n (wordSem.mem_load_byte_aux (stackSem.memory s) (mdomain s) (be s)) = SOME x ->
  read_bytearray ad n (wordSem.mem_load_byte_aux (stackSem.memory t) (mdomain t) (be t)) = SOME x.
Proof.
  intros jump off n; induction n as [|n IH] using N.peano_ind; intros ad k s t x [H E].
  - rewrite (proj1 (read_bytearray_def _ _ 0)) in *; exact E.
  - rewrite (proj2 (read_bytearray_def _ _ n)) in E. rewrite (proj2 (read_bytearray_def _ _ n)). cbv beta in E |- *.
    revert E. destruct (wordSem.mem_load_byte_aux (stackSem.memory s) (mdomain s) (be s) ad) as [b|] eqn:Eb;
      intros E; [|discriminate E].
    rewrite (mem_load_byte_aux_IMP _ _ _ _ _ _ _ (conj H Eb)).
    revert E. destruct (read_bytearray (ad + n2w 1)%w n (wordSem.mem_load_byte_aux (stackSem.memory s) (mdomain s) (be s))) as [bs|] eqn:Ebs;
      intros E; [|discriminate E].
    rewrite (IH _ _ _ _ _ (conj H Ebs)). exact E.
Qed.

End MemLemmas.

Section WriteBytes.
Context {a : N}.
Implicit Types m : word a -> word_loc a.

Lemma read_bytearray_cons_inv (ad : word a) n (g : word a -> option word8) ys :
  read_bytearray ad (SUC n) g = SOME ys ->
  exists b bs, g ad = SOME b /\ read_bytearray (ad + n2w 1)%w n g = SOME bs.
Proof.
  rewrite (proj2 (read_bytearray_def _ _ n)). cbv beta.
  destruct (g ad) as [b|]; [|discriminate].
  destruct (read_bytearray (ad + n2w 1)%w n g) as [bs|]; [|discriminate]. eauto.
Qed.

Lemma mem_load_byte_aux_SOME m d be (ad : word a) b :
  wordSem.mem_load_byte_aux m d be ad = SOME b ->
  byte_align ad IN d /\ exists v, m (byte_align ad) = Word v.
Proof.
  unfold wordSem.mem_load_byte_aux. destruct (m (byte_align ad)) as [v|l1 l2]; [|discriminate].
  destruct (classical_dec _); [|discriminate]. eauto.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "write_bytearray_IGNORE_non_aligned" *)
Theorem write_bytearray_IGNORE_non_aligned : forall m d be (b : word a) new_bytes (ad : word a),
  (forall x, b <> byte_align x) -> wordSem.write_bytearray ad new_bytes m d be b = m b.
Proof.
  intros m d be b new_bytes; induction new_bytes as [|h t IH]; intros ad Hb; [reflexivity|].
  cbn [wordSem.write_bytearray]. unfold wordSem.mem_store_byte_aux.
  destruct (wordSem.write_bytearray (ad + n2w 1)%w t m d be (byte_align ad)); [|reflexivity].
  destruct (classical_dec _); [|reflexivity].
  rewrite APPLY_UPDATE_THM. destruct (decide (byte_align ad = b)) as [E|]; [exfalso; apply (Hb ad); auto|].
  apply IH, Hb.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "write_bytearray_IGNORE" *)
Theorem write_bytearray_IGNORE : forall m m1 (d d1 : word a -> Prop) be new_bytes (ad : word a) x xx,
  d1 SUBSET d /\
  read_bytearray ad (LENGTH new_bytes) (wordSem.mem_load_byte_aux m1 d1 be) = SOME x /\ ~ (xx IN d1) ->
  wordSem.write_bytearray ad new_bytes m d be xx = m xx.
Proof.
  intros m m1 d d1 be new_bytes; induction new_bytes as [|h t IH]; intros ad x xx (Hs & Hr & Hx); [reflexivity|].
  rewrite LENGTH_cons_N in Hr. destruct (read_bytearray_cons_inv _ _ _ _ Hr) as (b & bs & Hb & Hbs).
  destruct (mem_load_byte_aux_SOME _ _ _ _ _ Hb) as [Hd1 _].
  cbn [wordSem.write_bytearray]. unfold wordSem.mem_store_byte_aux.
  destruct (wordSem.write_bytearray (ad + n2w 1)%w t m d be (byte_align ad)); [|reflexivity].
  destruct (classical_dec _); [|reflexivity].
  rewrite APPLY_UPDATE_THM. destruct (decide (byte_align ad = xx)) as [<-|]; [contradiction|].
  exact (IH _ _ _ (conj Hs (conj Hbs Hx))).
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "write_bytearray_EQ" *)
Theorem write_bytearray_EQ : forall (d d1 : word a -> Prop) be new_bytes (ad : word a) m1 m y x,
  d1 SUBSET d /\ (forall a0, a0 IN d1 -> m1 a0 = m a0 /\ a0 IN d) /\
  read_bytearray ad (LENGTH new_bytes) (wordSem.mem_load_byte_aux m1 d1 be) = SOME y /\ m1 x = m x ->
  wordSem.write_bytearray ad new_bytes m1 d1 be x = wordSem.write_bytearray ad new_bytes m d be x.
Proof.
  intros d d1 be new_bytes; induction new_bytes as [|h t IH]; intros ad m1 m y x (Hs & Hm & Hr & Hx); [exact Hx|].
  rewrite LENGTH_cons_N in Hr. destruct (read_bytearray_cons_inv _ _ _ _ Hr) as (b & bs & Hb & Hbs).
  destruct (mem_load_byte_aux_SOME _ _ _ _ _ Hb) as [Hd1 _].
  destruct (Hm _ Hd1) as [Hma Hd].
  assert (IHa : forall z, m1 z = m z ->
            wordSem.write_bytearray (ad + n2w 1)%w t m1 d1 be z = wordSem.write_bytearray (ad + n2w 1)%w t m d be z)
    by (intros z Hz; exact (IH _ _ _ _ _ (conj Hs (conj Hm (conj Hbs Hz))))).
  cbn [wordSem.write_bytearray]. unfold wordSem.mem_store_byte_aux.
  rewrite (IHa _ Hma).
  destruct (wordSem.write_bytearray (ad + n2w 1)%w t m d be (byte_align ad)); [|exact Hx].
  destruct (classical_dec (byte_align ad IN d1)) as [_|]; [|contradiction].
  destruct (classical_dec (byte_align ad IN d)) as [_|]; [|contradiction].
  rewrite !APPLY_UPDATE_THM. destruct (decide (byte_align ad = x)); [reflexivity|exact (IHa _ Hx)].
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "write_bytearray_lemma" *)
Theorem write_bytearray_lemma : forall new_bytes (ad : word a) m1 d1 be x p m d,
  STAR (memory m1 d1) p (fun2set (m, d)) /\
  read_bytearray ad (LENGTH new_bytes) (wordSem.mem_load_byte_aux m1 d1 be) = SOME x ->
  STAR (memory (wordSem.write_bytearray ad new_bytes m1 d1 be) d1) p
    (fun2set (wordSem.write_bytearray ad new_bytes m d be, d)).
Proof.
  intros new_bytes ad m1 d1 be x p m d [H Hr]. apply STAR_alt in H as (u & Hu & Hmu & Hp).
  unfold memory in Hmu; subst u.
  assert (Hin : forall a0, a0 IN d1 -> m1 a0 = m a0 /\ a0 IN d).
  { intros a0 Ha. assert (Hf : fun2set (m1, d1) (a0, m1 a0)) by (apply fun2set_thm; split; [reflexivity|exact Ha]).
    apply Hu, fun2set_thm in Hf as [E Hd]. split; [symmetry; exact E|exact Hd]. }
  assert (Hs : d1 SUBSET d) by (intros a0 Ha; exact (proj2 (Hin a0 Ha))).
  assert (Weq : forall a0, a0 IN d1 ->
            wordSem.write_bytearray ad new_bytes m1 d1 be a0 = wordSem.write_bytearray ad new_bytes m d be a0)
    by (intros a0 Ha; exact (write_bytearray_EQ _ _ _ _ _ _ _ _ _ (conj Hs (conj Hin (conj Hr (proj1 (Hin a0 Ha))))))).
  apply STAR_alt. exists (fun2set (wordSem.write_bytearray ad new_bytes m1 d1 be, d1)).
  split; [|split; [reflexivity|]].
  - intros [a0 z] Hz. apply fun2set_thm in Hz as [E Ha]. apply fun2set_thm.
    split; [rewrite <- E; symmetry; apply Weq, Ha|exact (Hs _ Ha)].
  - replace (fun2set (wordSem.write_bytearray ad new_bytes m d be, d) DIFF
               fun2set (wordSem.write_bytearray ad new_bytes m1 d1 be, d1))
      with (fun2set (m, d) DIFF fun2set (m1, d1)); [exact Hp|].
    apply set_ext; intros [a0 z]. unfold pred_set.DIFF, pred_set.IN.
    rewrite !fun2set_thm. unfold pred_set.IN.
    destruct (classic (d1 a0)) as [Ha|Ha].
    + rewrite (Weq a0 Ha), (proj1 (Hin a0 Ha)).
      split; intros [[E _] Hn]; exfalso; apply Hn; (split; [exact E|exact Ha]).
    + rewrite (write_bytearray_IGNORE m m1 d d1 be new_bytes ad x a0 (conj Hs (conj Hr Ha))).
      split; intros [[E Hd] _]; (split; [split; assumption|intros [_ Ha']; exact (Ha Ha')]).
Qed.

End WriteBytes.

Section Labels.
Context {a : N}.

Lemma EMPTY_UNION_EMPTY {B} : (EMPTY : B -> Prop) UNION EMPTY = EMPTY.
Proof. sets. Qed.

Ltac lab_simpl := cbn [get_labels stack_remove.single_stack_alloc stack_remove.single_stack_free
                       stack_remove.halt_inst]; rewrite ?EMPTY_UNION_EMPTY.

Lemma get_labels_stack_alloc_f : forall f jump k n,
  get_labels (@stack_remove.stack_alloc_f a f jump k n) = EMPTY.
Proof.
  induction f as [|f IH]; intros jump k n; cbn [stack_remove.stack_alloc_f]; [reflexivity|].
  destruct (n =? 0); [reflexivity|]. destruct (n <=? stack_remove.max_stack_alloc);
    lab_simpl; [destruct jump; lab_simpl; reflexivity|].
  rewrite IH. destruct jump; lab_simpl; reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "get_labels_stack_alloc" *)
Theorem get_labels_stack_alloc : forall jump k n, get_labels (@stack_remove.stack_alloc a jump k n) = EMPTY.
Proof. intros; apply get_labels_stack_alloc_f. Qed.

Lemma get_labels_stack_free_f : forall f k n, get_labels (@stack_remove.stack_free_f a f k n) = EMPTY.
Proof.
  induction f as [|f IH]; intros k n; cbn [stack_remove.stack_free_f]; [reflexivity|].
  destruct (n =? 0); [reflexivity|]. destruct (n <=? stack_remove.max_stack_alloc); lab_simpl; [reflexivity|].
  rewrite IH; lab_simpl; reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "get_labels_stack_free" *)
Theorem get_labels_stack_free : forall k n, get_labels (@stack_remove.stack_free a k n) = EMPTY.
Proof. intros; apply get_labels_stack_free_f. Qed.

Lemma get_labels_upshift_f : forall f r n, get_labels (@stack_remove.upshift_f a f r n) = EMPTY.
Proof.
  induction f as [|f IH]; intros r n; cbn [stack_remove.upshift_f]; [reflexivity|].
  destruct (n <=? stack_remove.max_stack_alloc); lab_simpl; [reflexivity|]. rewrite IH; lab_simpl; reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "get_labels_upshift" *)
Theorem get_labels_upshift : forall n n0, get_labels (@stack_remove.upshift a n n0) = EMPTY.
Proof. intros; apply get_labels_upshift_f. Qed.

Lemma get_labels_downshift_f : forall f r n, get_labels (@stack_remove.downshift_f a f r n) = EMPTY.
Proof.
  induction f as [|f IH]; intros r n; cbn [stack_remove.downshift_f]; [reflexivity|].
  destruct (n <=? stack_remove.max_stack_alloc); lab_simpl; [reflexivity|]. rewrite IH; lab_simpl; reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "get_labels_downshift" *)
Theorem get_labels_downshift : forall n n0, get_labels (@stack_remove.downshift a n n0) = EMPTY.
Proof. intros; apply get_labels_downshift_f. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "get_labels_comp" *)
Theorem get_labels_comp : forall jump off k (e : prog a),
  get_labels (stack_remove.comp jump off k e) = get_labels e.
Proof.
  intros jump off k e.
  induction e as [ret dest h Hr Hh|p1 p2 IH1 IH2|c0 r ri p1 p2 IH1 IH2|p IH|p Hp] using prog_nested_ind.
  - destruct ret as [[p1 [lr [l1 l2]]]|]; [|reflexivity].
    destruct h as [[p2 [k1 k2]]|]; cbn [stack_remove.comp get_labels];
      rewrite (Hr p1 _ eq_refl); [rewrite (Hh p2 _ eq_refl)|]; reflexivity.
  - cbn [stack_remove.comp get_labels]; rewrite IH1, IH2; reflexivity.
  - cbn [stack_remove.comp get_labels]; rewrite IH1, IH2; reflexivity.
  - cbn [stack_remove.comp get_labels]; exact IH.
  - destruct p; try contradiction; cbn [stack_remove.comp]; try reflexivity.
    all: repeat (match goal with |- context [if ?b then _ else _] => destruct b end);
         cbn [get_labels stack_remove.stack_store stack_remove.stack_load stack_remove.copy_loop
              stack_remove.copy_each list_Seq];
         rewrite ?get_labels_stack_alloc, ?get_labels_stack_free, ?get_labels_upshift,
                 ?get_labels_downshift, ?EMPTY_UNION_EMPTY; reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "code_rel_loc_check" *)
Theorem code_rel_loc_check : forall jump off k (c1 c2 : spt (prog a)) l1 l2,
  code_rel jump off k c1 c2 /\ loc_check c1 (l1, l2) -> loc_check c2 (l1, l2).
Proof.
  intros jump off k c1 c2 l1 l2 [[Hc Hd] Hl]. unfold loc_check in *.
  destruct Hl as [[-> Hin]|(n & e & He & Hin)].
  - left; split; [reflexivity|]. rewrite Hd. left; exact Hin.
  - right. destruct (Hc _ _ He) as [_ He']. exists n, (stack_remove.comp jump off k e).
    split; [exact He'|rewrite get_labels_comp; exact Hin].
Qed.

End Labels.

Section Syntax.
Context {a : N}.

Lemma In_store_list_Temp n : n < 32 -> In (Temp (n2w n)) stack_remove.store_list.
Proof.
  intros H. assert (Hd : n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8 \/ n = 9 \/ n = 10 \/ n = 11 \/ n = 12 \/ n = 13 \/ n = 14 \/ n = 15 \/ n = 16 \/ n = 17 \/ n = 18 \/ n = 19 \/ n = 20 \/ n = 21 \/ n = 22 \/ n = 23 \/ n = 24 \/ n = 25 \/ n = 26 \/ n = 27 \/ n = 28 \/ n = 29 \/ n = 30 \/ n = 31) by lia.
  unfold stack_remove.store_list.
  repeat (destruct Hd as [->|Hd]; [cbn [In]; repeat (first [left; reflexivity|right])|]).
  subst n; cbn [In]; repeat (first [left; reflexivity|right]).
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "name_cases" *)
Theorem name_cases : forall name, name <> CurrHeap -> MEM name stack_remove.store_list.
Proof.
  intros name H; apply MEM_In. destruct name; try (exfalso; apply H; reflexivity).
  all: try (unfold stack_remove.store_list; cbn [In]; repeat (first [left; reflexivity|right]); fail).
  rewrite <- (n2w_w2n w). apply In_store_list_Temp.
  pose proof (w2n_lt w) as Hl. exact Hl.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "prog_comp_eta" *)
Theorem prog_comp_eta : forall {K : Type}, @stack_remove.prog_comp a K = fun jump off k '(n, p) => (n, stack_remove.comp jump off k p).
Proof. reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "FST_prog_comp" *)
Theorem FST_prog_comp : forall {K : Type} jump off k (pp : K * prog a), FST (stack_remove.prog_comp jump off k pp) = FST pp.
Proof. intros K jump off k [n p]; reflexivity. Qed.

End Syntax.

Section SyntaxThms.
Context {a : N}.

Lemma extract_labels_alloc_f : forall f jump k n,
  extract_labels (@stack_remove.stack_alloc_f a f jump k n) = [].
Proof.
  induction f as [|f IH]; intros jump k n; cbn [stack_remove.stack_alloc_f]; [reflexivity|].
  destruct (n =? 0); [reflexivity|].
  destruct (n <=? stack_remove.max_stack_alloc); cbn [stack_remove.single_stack_alloc stack_remove.halt_inst];
    destruct jump; cbn [extract_labels app]; rewrite ?IH; reflexivity.
Qed.

Lemma extract_labels_free_f : forall f k n, extract_labels (@stack_remove.stack_free_f a f k n) = [].
Proof.
  induction f as [|f IH]; intros k n; cbn [stack_remove.stack_free_f]; [reflexivity|].
  destruct (n =? 0); [reflexivity|].
  destruct (n <=? stack_remove.max_stack_alloc); cbn [stack_remove.single_stack_free extract_labels app];
    rewrite ?IH; reflexivity.
Qed.

Lemma extract_labels_upshift_f : forall f r n, extract_labels (@stack_remove.upshift_f a f r n) = [].
Proof.
  induction f as [|f IH]; intros r n; cbn [stack_remove.upshift_f]; [reflexivity|].
  destruct (n <=? stack_remove.max_stack_alloc); cbn [extract_labels app]; rewrite ?IH; reflexivity.
Qed.

Lemma extract_labels_downshift_f : forall f r n, extract_labels (@stack_remove.downshift_f a f r n) = [].
Proof.
  induction f as [|f IH]; intros r n; cbn [stack_remove.downshift_f]; [reflexivity|].
  destruct (n <=? stack_remove.max_stack_alloc); cbn [extract_labels app]; rewrite ?IH; reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "stack_remove_lab_pres" *)
Theorem stack_remove_lab_pres : forall jump off k (p : prog a),
  extract_labels p = extract_labels (stack_remove.comp jump off k p).
Proof.
  intros jump off k p.
  induction p as [ret dest h Hr Hh|p1 p2 IH1 IH2|c0 r ri p1 p2 IH1 IH2|p IH|p Hp] using prog_nested_ind.
  - destruct ret as [[p1 [lr [l1 l2]]]|]; [|reflexivity].
    destruct h as [[p2 [k1 k2]]|]; cbn [stack_remove.comp extract_labels];
      rewrite <- (Hr p1 _ eq_refl); [rewrite <- (Hh p2 _ eq_refl)|]; reflexivity.
  - cbn [stack_remove.comp extract_labels]; rewrite <- IH1, <- IH2; reflexivity.
  - cbn [stack_remove.comp extract_labels]; rewrite <- IH1, <- IH2; reflexivity.
  - cbn [stack_remove.comp extract_labels]; exact IH.
  - destruct p; try contradiction; cbn [stack_remove.comp]; try reflexivity.
    all: repeat (match goal with |- context [if ?b then _ else _] => destruct b end);
         unfold stack_remove.stack_store, stack_remove.stack_load, stack_remove.copy_loop,
                stack_remove.copy_each, stack_remove.stack_alloc, stack_remove.stack_free,
                stack_remove.upshift, stack_remove.downshift; cbn [list_Seq];
         cbn [extract_labels app];
         rewrite ?extract_labels_alloc_f, ?extract_labels_free_f, ?extract_labels_upshift_f,
                 ?extract_labels_downshift_f; cbn [app]; reflexivity.
Qed.

Lemma call_args_upshift_f : forall f r n, call_args (@stack_remove.upshift_f a f r n) 1 2 3 4 0 = true.
Proof.
  induction f as [|f IH]; intros r n; cbn [stack_remove.upshift_f]; [reflexivity|].
  destruct (n <=? stack_remove.max_stack_alloc); cbn [call_args andb]; rewrite ?IH; reflexivity.
Qed.

Lemma call_args_downshift_f : forall f r n, call_args (@stack_remove.downshift_f a f r n) 1 2 3 4 0 = true.
Proof.
  induction f as [|f IH]; intros r n; cbn [stack_remove.downshift_f]; [reflexivity|].
  destruct (n <=? stack_remove.max_stack_alloc); cbn [call_args andb]; rewrite ?IH; reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "upshift_downshift_call_args" *)
Theorem upshift_downshift_call_args : forall n n0,
  call_args (@stack_remove.upshift a n n0) 1 2 3 4 0 /\ call_args (@stack_remove.downshift a n n0) 1 2 3 4 0.
Proof. intros; split; [apply call_args_upshift_f|apply call_args_downshift_f]. Qed.

End SyntaxThms.

Section CallArgs.
Context {a : N}.

Lemma call_args_alloc_f : forall f jump k n, call_args (@stack_remove.stack_alloc_f a f jump k n) 1 2 3 4 0 = true.
Proof.
  induction f as [|f IH]; intros jump k n; cbn [stack_remove.stack_alloc_f]; [reflexivity|].
  destruct (n =? 0); [reflexivity|].
  destruct (n <=? stack_remove.max_stack_alloc); destruct jump; cbn [call_args andb]; rewrite ?IH; reflexivity.
Qed.

Lemma call_args_free_f : forall f k n, call_args (@stack_remove.stack_free_f a f k n) 1 2 3 4 0 = true.
Proof.
  induction f as [|f IH]; intros k n; cbn [stack_remove.stack_free_f]; [reflexivity|].
  destruct (n =? 0); [reflexivity|].
  destruct (n <=? stack_remove.max_stack_alloc); cbn [call_args andb]; rewrite ?IH; reflexivity.
Qed.

Lemma call_args_comp jump off k : forall p : prog a,
  call_args p 1 2 3 4 0 = true -> call_args (stack_remove.comp jump off k p) 1 2 3 4 0 = true.
Proof.
  intros p; induction p as [ret dest h Hr Hh|p1 p2 IH1 IH2|c0 r ri p1 p2 IH1 IH2|p IH|p Hp]
    using prog_nested_ind; intros H.
  - destruct ret as [[p1 [lr [l1 l2]]]|]; [|exact H].
    destruct h as [[p2 [k1 k2]]|]; cbn [stack_remove.comp call_args] in H |- *;
      repeat (match goal with Hx : (_ && _) = true |- _ => apply andb_true_iff in Hx as [? ?] end);
      repeat (apply andb_true_iff; split); try assumption;
      first [apply (Hr p1 _ eq_refl); assumption|apply (Hh p2 _ eq_refl); assumption].
  - cbn [stack_remove.comp call_args] in H |- *; apply andb_true_iff in H as [H1 H2].
    apply andb_true_iff; split; [apply IH1, H1|apply IH2, H2].
  - cbn [stack_remove.comp call_args] in H |- *; apply andb_true_iff in H as [H1 H2].
    apply andb_true_iff; split; [apply IH1, H1|apply IH2, H2].
  - cbn [stack_remove.comp call_args] in H |- *; apply IH, H.
  - destruct p; try contradiction; cbn [stack_remove.comp]; try exact H.
    all: repeat (match goal with |- context [if ?b then _ else _] => destruct b end);
         unfold stack_remove.stack_store, stack_remove.stack_load, stack_remove.copy_loop,
                stack_remove.copy_each, stack_remove.stack_alloc, stack_remove.stack_free,
                stack_remove.upshift, stack_remove.downshift; cbn [list_Seq call_args andb];
         rewrite ?call_args_alloc_f, ?call_args_free_f, ?call_args_upshift_f, ?call_args_downshift_f;
         reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "stack_remove_call_args" *)
Theorem stack_remove_call_args : forall jump off gen_gc n k pos (p p' : list (N * prog a)),
  stack_remove.compile jump off gen_gc n k pos p = p' /\
  EVERY (fun p => call_args p 1 2 3 4 0) (MAP SND p) ->
  EVERY (fun p => call_args p 1 2 3 4 0) (MAP SND p').
Proof.
  intros jump off gen_gc n k pos p p' [<- H]. unfold stack_remove.compile, is_true in *.
  unfold stack_remove.init_stubs; cbn [app MAP EVERY SND].
  do 3 (match goal with |- (?x && _)%bool = true => replace x with true by reflexivity end; cbn [andb]).
  induction p as [|[m q] p IH]; [reflexivity|].
  cbn [MAP EVERY SND stack_remove.prog_comp] in H |- *. apply andb_true_iff in H as [H1 H2].
  apply andb_true_iff; split; [apply call_args_comp, H1|apply IH, H2].
Qed.

End CallArgs.


(** ** Galette-only helpers *)

Lemma LENGTH_app_N {A} (l1 l2 : list A) : LENGTH (l1 ++ l2) = LENGTH l1 + LENGTH l2.
Proof. rewrite !LENGTH_length, length_app; lia. Qed.

Lemma EL_LENGTH_APPEND_N {A} `{Inhabited A} (ys zs : list A) z : EL (LENGTH ys) (ys ++ z :: zs) = z.
Proof.
  induction ys as [|y ys IH]; [reflexivity|].
  cbn [app]. rewrite LENGTH_cons_N, EL_SUC. exact IH.
Qed.

Lemma LUPDATE_LENGTH_APPEND_N {A} (ys zs : list A) z v :
  LUPDATE v (LENGTH ys) (ys ++ z :: zs) = ys ++ v :: zs.
Proof.
  induction ys as [|y ys IH]; [reflexivity|].
  cbn [app]. rewrite LENGTH_cons_N, (proj2 (proj2 (LUPDATE_def))), IH. reflexivity.
Qed.

Section SepHelpers.
Context {A B : Type}.
Implicit Types p q r : (A -> Prop) -> Prop.

Lemma STAR_mono p p' q s : (forall u, p u -> p' u) -> STAR p q s -> STAR p' q s.
Proof. intros H Hs; apply STAR_alt in Hs as (u & Hu & Hp & Hq); apply STAR_alt; eauto. Qed.

Lemma STAR_rot3 p q r : STAR (STAR p q) r = STAR q (STAR r p).
Proof. rewrite (STAR_COMM p q), <- STAR_ASSOC, (STAR_COMM p r). reflexivity. Qed.

Lemma STAR_swap_l p q r : STAR p (STAR q r) = STAR q (STAR p r).
Proof. rewrite STAR_ASSOC, (STAR_COMM p q), <- STAR_ASSOC; reflexivity. Qed.

End SepHelpers.

Section Fun2setHelpers.
Context {A B : Type} `{EqDecision B}.

(** Read through a separation assertion headed by a single cell. *)
Lemma sep_read (d : B -> Prop) ad (x : A) p f :
  STAR (one (ad, x)) p (fun2set (f, d)) -> f ad = x /\ ad IN d.
Proof. intros Hs; apply one_fun2set in Hs as (H1 & H2 & _); auto. Qed.

(** Write through a separation assertion headed by a single cell. *)
Lemma sep_write (d : B -> Prop) ad (x y : A) p f :
  STAR (one (ad, x)) p (fun2set (f, d)) -> STAR (one (ad, y)) p (fun2set ((ad =+ y) f, d)).
Proof. intros Hs; rewrite STAR_COMM; exact (write_fun2set d y ad x p f Hs). Qed.

End Fun2setHelpers.

Section Batch1.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Local Open Scope word_scope.

Lemma bytes_in_word_shift (Hg : good_dimindex a) : (bytes_in_word : word a) = n2w (2 ** word_shift a).
Proof. unfold bytes_in_word, word_shift. destruct Hg as [E|E]; rewrite E; reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "bytes_in_word_word_shift" *)
Theorem bytes_in_word_word_shift : forall n : word a,
  good_dimindex a /\ (w2n (bytes_in_word : word a) * w2n n < dimword a)%N ->
  (bytes_in_word * n) >>> word_shift a = n.
Proof.
  intros n [Hg Hb]. rewrite (bytes_in_word_shift Hg) in *.
  assert (Hp : (2 ** word_shift a < dimword a)%N).
  { rewrite dimword_pow. apply N.pow_lt_mono_r; [lia|]. unfold word_shift.
    destruct Hg as [E|E]; rewrite E; cbn; lia. }
  rewrite w2n_n2w, N.mod_small in Hb by exact Hp.
  apply word_eq_w2n. rewrite w2n_lsr. unfold word_mul. rewrite w2n_n2w, (w2n_n2w (2 ** word_shift a)).
  rewrite (N.mod_small (2 ** word_shift a)) by exact Hp.
  rewrite N.mod_small by exact Hb. rewrite N.mul_comm, N.div_mul; [reflexivity|].
  apply N.pow_nonzero; lia.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "lsl_word_shift" *)
Theorem lsl_word_shift : forall w : word a, good_dimindex a -> w << word_shift a = w * bytes_in_word.
Proof. intros w Hg. rewrite WORD_MUL_LSL, (bytes_in_word_shift Hg). word_ring. Qed.

End Batch1.


Section Batch2.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.

(** Galette-only: [state_rel] with its memory assertion split off the
    first conjuncts. *)
Ltac sr_destr H :=
  unfold state_rel in H; cbv zeta in H; destruct_ands;
  match goal with
  | Hm : match FLOOKUP (regs ?t) (?k + 1) with _ => _ end |- _ =>
      let E := fresh "Ebase" in let base := fresh "base" in
      destruct (FLOOKUP (regs t) (k + 1)) as [[base|]|] eqn:E; try contradiction;
      destruct_ands
  end.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_get_var_k" *)
Theorem state_rel_get_var_k : forall jump off k s t,
  state_rel jump off k s t ->
  exists c0 : word a,
    get_var (k + 1) t = SOME (Word c0) /\
    dimindex a DIV 8 * stack_remove.max_stack_alloc <= w2n c0 /\
    w2n c0 + w2n (bytes_in_word : word a) * LENGTH (stack s) < dimword a /\
    get_var k t = SOME (Word (c0 + bytes_in_word * n2w (stack_space s))%w) /\
    STAR (STAR (STAR (STAR (memory (stackSem.memory s) (mdomain s))
        (word_list (the_SOME_Word (FLOOKUP (store s) BitmapBase) << word_shift a)%w
           (MAP Word (bitmaps s) ++ MAP Word (wordSem.buffer_buffer (data_buffer s)))))
        (word_list_exists ((the_SOME_Word (FLOOKUP (store s) BitmapBase) << word_shift a) +
             bytes_in_word * n2w (LENGTH (wordSem.buffer_buffer (data_buffer s)) + LENGTH (bitmaps s)))%w
           (wordSem.space_left (data_buffer s))))
        (word_store c0 (store s)))
      (word_list c0 (stack s))
      (fun2set (stackSem.memory t, mdomain t)).
Proof.
  intros jump off k s t H. sr_destr H.
  exists base. unfold get_var. rewrite Ebase. repeat split; try assumption.
  all: try (rewrite <- map_app, N.add_comm, <- LENGTH_app_N; assumption).
Qed.

Lemma store_list_no_CurrHeap : ~ In CurrHeap stack_remove.store_list.
Proof. unfold stack_remove.store_list; cbn [In]; intros H; repeat (destruct H as [H|H]; [discriminate H|]); exact H. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "word_store_CurrHeap" *)
Theorem word_store_CurrHeap : forall (base : word a) s x,
  word_store base (store s |+ (CurrHeap, x)) = word_store base (store s).
Proof.
  intros base s x. unfold word_store. apply (f_equal (word_list_rev base)). apply map_ext_in. intros name Hin.
  rewrite FLOOKUP_UPDATE. destruct (decide (CurrHeap = name)) as [<-|]; [|reflexivity].
  exfalso; exact (store_list_no_CurrHeap Hin).
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_mem_load_imp" *)
Theorem state_rel_mem_load_imp : forall jump off k s t x w,
  state_rel jump off k s t /\ mem_load x s = SOME w -> mem_load x t = SOME w.
Proof.
  intros jump off k s t x w [H E]. unfold mem_load in *.
  destruct (classical_dec (x IN mdomain s)) as [Hd|]; [|discriminate E].
  destruct (state_rel_read _ _ _ _ _ _ (conj H Hd)) as [Hd' Et].
  destruct (classical_dec (x IN mdomain t)) as [_|]; [|contradiction].
  rewrite Et; exact E.
Qed.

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

Lemma state_rel_regs jump off k s t n :
  state_rel jump off k s t -> n < k -> FLOOKUP (regs t) n = FLOOKUP (regs s) n.
Proof. intros H Hn; unfold state_rel in H; destruct_ands; auto. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_word_exp" *)
Theorem state_rel_word_exp : forall jump off k t s e w,
  state_rel jump off k s t /\ reg_bound_exp e k /\ word_exp s e = SOME w ->
  word_exp t e = SOME w.
Proof.
  intros jump off k t s e. revert e.
  enough (G : forall e, forall w, state_rel jump off k s t -> reg_bound_exp e k = true ->
                word_exp s e = SOME w -> word_exp t e = SOME w)
    by (intros e w (H1 & H2 & H3); exact (G e w H1 H2 H3)).
  induction e as [w0|n|nm|e IH|op l IH|sh e1 e2 IH1 IH2] using exp_nested_ind;
    intros w H Hb He; cbn [word_exp reg_bound_exp] in Hb, He |- *.
  - exact He.
  - apply N.ltb_lt in Hb. rewrite (state_rel_regs _ _ _ _ _ _ H Hb). exact He.
  - discriminate Hb.
  - destruct (word_exp s e) as [w1|] eqn:E1; [|discriminate He].
    rewrite (IH w1 H Hb eq_refl).
    destruct (mem_load w1 s) as [v|] eqn:Em; [|discriminate He].
    rewrite (state_rel_mem_load_imp _ _ _ _ _ _ _ (conj H Em)). exact He.
  - cbv zeta in He |- *.
    assert (Hm : EVERY IS_SOME (MAP (word_exp s) l) = true ->
                 MAP (word_exp t) l = MAP (word_exp s) l).
    { clear He. induction l as [|e l IHl]; intros Hs; [reflexivity|].
      cbn [MAP EVERY] in Hb, Hs |- *. apply andb_true_iff in Hb as [Hb1 Hb2].
      apply andb_true_iff in Hs as [Hs1 Hs2]. inversion IH as [|? ? IHe IHr]; subst.
      rewrite (IHl IHr Hb2 Hs2). f_equal.
      destruct (word_exp s e) as [v|] eqn:Ev; [|discriminate Hs1].
      exact (IHe v H Hb1 eq_refl). }
    destruct (EVERY IS_SOME (MAP (word_exp s) l)) eqn:Ee; [|discriminate He].
    rewrite (Hm eq_refl), Ee. exact He.
  - apply andb_true_iff in Hb as [Hb1 Hb2].
    destruct (word_exp s e1) as [w1|] eqn:E1; [|discriminate He].
    destruct (word_exp s e2) as [w2|] eqn:E2; [|discriminate He].
    rewrite (IH1 w1 H Hb1 eq_refl), (IH2 w2 H Hb2 eq_refl). exact He.
Qed.

(** Galette-only: the memory assertion is preserved by any update that
    agrees with the new abstract memory on its domain and leaves the rest. *)
Lemma memory_frame {K V : Type} (sm m sm' m' : K -> V) sd dm p :
  STAR (memory sm sd) p (fun2set (m, dm)) ->
  (forall b, b IN sd -> m' b = sm' b) -> (forall b, ~ b IN sd -> m' b = m b) ->
  STAR (memory sm' sd) p (fun2set (m', dm)).
Proof.
  intros H Hin Hout.
  assert (Hag : forall b, b IN sd -> b IN dm /\ m b = sm b)
    by (intros b Hb; exact (memory_fun2set_IMP_read _ _ _ _ _ _ (conj H Hb))).
  apply STAR_alt in H as (u & Hu & Hmu & Hp). unfold memory in Hmu; subst u.
  apply STAR_alt. exists (fun2set (sm', sd)). split; [|split; [reflexivity|]].
  - intros [b z] Hz. apply fun2set_thm in Hz as [E Hb]. apply fun2set_thm.
    split; [rewrite Hin by exact Hb; exact E|exact (proj1 (Hag b Hb))].
  - replace (fun2set (m', dm) DIFF fun2set (sm', sd)) with (fun2set (m, dm) DIFF fun2set (sm, sd)); [exact Hp|].
    apply set_ext; intros [b z]. unfold pred_set.DIFF, pred_set.IN.
    rewrite !fun2set_thm. unfold pred_set.IN.
    destruct (classic (sd b)) as [Hb|Hb].
    + destruct (Hag b Hb) as [_ E1]. rewrite (Hin b Hb), E1.
      split; intros [[E _] Hn]; exfalso; apply Hn; (split; [exact E|exact Hb]).
    + rewrite (Hout b Hb).
      split; intros [[E Hd] _]; (split; [split; assumption|intros [_ Hb']; exact (Hb Hb')]).
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "memory_write" *)
Theorem memory_write {K V : Type} `{EK : EqDecision K} : forall (x : K) sd dm (sm : K -> V) p m y,
  x IN sd /\ x IN dm /\ STAR (memory sm sd) p (fun2set (m, dm)) ->
  STAR (memory ((x =+ y) sm) sd) p (fun2set ((x =+ y) m, dm)).
Proof.
  intros x sd dm sm p m y (Hx & _ & H).
  apply (memory_frame _ _ _ _ _ _ _ H).
  - intros b Hb. rewrite !APPLY_UPDATE_THM. destruct (decide (x = b)); [reflexivity|].
    exact (proj2 (memory_fun2set_IMP_read _ _ _ _ _ _ (conj H Hb))).
  - intros b Hb. rewrite APPLY_UPDATE_THM. destruct (decide (x = b)) as [<-|]; [contradiction|reflexivity].
Qed.

Lemma sr_mem_assoc (M W1 W2 S L : (word a * word_loc a -> Prop) -> Prop) :
  STAR (STAR (STAR (STAR M W1) W2) S) L = STAR M (STAR (STAR (STAR W1 W2) S) L).
Proof. rewrite !STAR_ASSOC. reflexivity. Qed.

(** Galette-only: [state_rel] after the same memory write on both sides. *)
Lemma state_rel_write jump off k s t x y :
  state_rel jump off k s t -> x IN mdomain s ->
  state_rel jump off k (set_memory ((x =+ y) (stackSem.memory s)) s)
                       (set_memory ((x =+ y) (stackSem.memory t)) t).
Proof.
  intros H Hx. pose proof (state_rel_read _ _ _ _ _ _ (conj H Hx)) as [Hxt _].
  unfold state_rel in *; cbv zeta in *; stk_fields.
  destruct_ands. repeat (split; [assumption|]).
  destruct (FLOOKUP (regs t) (k + 1)) as [[base|]|]; try contradiction.
  destruct_ands. repeat (split; [assumption|]).
  rewrite sr_mem_assoc in *. apply memory_write. auto.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_mem_store" *)
Theorem state_rel_mem_store : forall jump off k s t x y s' t',
  state_rel jump off k s t /\ mem_store x y s = SOME s' /\ mem_store x y t = SOME t' ->
  state_rel jump off k s' t'.
Proof.
  intros jump off k s t x y s' t' (H & Es & Et). unfold mem_store in Es, Et.
  destruct (classical_dec (x IN mdomain s)) as [Hx|]; [|discriminate Es].
  destruct (classical_dec (x IN mdomain t)); [|discriminate Et].
  injection Es as <-; injection Et as <-. apply state_rel_write; assumption.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_mem_store_32" *)
Theorem state_rel_mem_store_32 : forall jump off k s t (ad : word a) b z,
  state_rel jump off k s t /\ wordSem.mem_store_32 (stackSem.memory s) (mdomain s) (be s) ad b = SOME z ->
  exists y, wordSem.mem_store_32 (stackSem.memory t) (mdomain t) (be t) ad b = SOME y /\
    state_rel jump off k (set_memory z s) (set_memory y t).
Proof.
  intros jump off k s t ad b z [H E]. rewrite (state_rel_be _ _ _ _ _ H).
  unfold wordSem.mem_store_32 in *. destruct (aligned 2 ad); [|discriminate E].
  destruct (stackSem.memory s (byte_align ad)) as [v|l1 l2] eqn:Em; [|discriminate E].
  destruct (classical_dec (byte_align ad IN mdomain s)) as [Hd|]; [|discriminate E].
  destruct (state_rel_read _ _ _ _ _ _ (conj H Hd)) as [Hd' Et]. rewrite Et, Em.
  destruct (classical_dec _); [|contradiction].
  injection E as <-. eexists; split; [reflexivity|]. apply state_rel_write; assumption.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_mem_store_byte_aux" *)
Theorem state_rel_mem_store_byte_aux : forall jump off k s t (ad : word a) b z,
  state_rel jump off k s t /\ wordSem.mem_store_byte_aux (stackSem.memory s) (mdomain s) (be s) ad b = SOME z ->
  exists y, wordSem.mem_store_byte_aux (stackSem.memory t) (mdomain t) (be t) ad b = SOME y /\
    state_rel jump off k (set_memory z s) (set_memory y t).
Proof.
  intros jump off k s t ad b z [H E]. rewrite (state_rel_be _ _ _ _ _ H).
  unfold wordSem.mem_store_byte_aux in *.
  destruct (stackSem.memory s (byte_align ad)) as [v|l1 l2] eqn:Em; [|discriminate E].
  destruct (classical_dec (byte_align ad IN mdomain s)) as [Hd|]; [|discriminate E].
  destruct (state_rel_read _ _ _ _ _ _ (conj H Hd)) as [Hd' Et]. rewrite Et, Em.
  destruct (classical_dec _); [|contradiction].
  injection E as <-. eexists; split; [reflexivity|]. apply state_rel_write; assumption.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_get_fp_var" *)
Theorem state_rel_get_fp_var : forall jump off k s t n,
  state_rel jump off k s t -> get_fp_var n s = get_fp_var n t.
Proof. intros jump off k s t n H; unfold state_rel in H; destruct_ands; unfold get_fp_var; congruence. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_set_fp_var" *)
Theorem state_rel_set_fp_var : forall jump off k s t n v,
  state_rel jump off k s t -> state_rel jump off k (set_fp_var n v s) (set_fp_var n v t).
Proof.
  intros jump off k s t n v H. unfold state_rel, set_fp_var in *; cbv zeta in *; stk_fields.
  destruct_ands. repeat (split; [try congruence; assumption|]). assumption.
Qed.

End Batch2.


Section Batch3.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.

Lemma sr_get_var jump off k s t n :
  state_rel jump off k s t -> n < k -> get_var n t = get_var n s.
Proof. intros H Hn; unfold get_var; exact (state_rel_regs _ _ _ _ _ _ H Hn). Qed.

Lemma sr_exp_addr jump off k s t ad w :
  state_rel jump off k s t -> ad < k ->
  word_exp t (wordLang.Op asm.Add [wordLang.Var ad; wordLang.Const w]) =
  word_exp s (wordLang.Op asm.Add [wordLang.Var ad; wordLang.Const w]).
Proof. intros H Hn; cbn [word_exp MAP]; rewrite (state_rel_regs _ _ _ _ _ _ H Hn); reflexivity. Qed.

Ltac ltb_facts :=
  repeat match goal with
  | Hx : (_ && _) = true |- _ => apply andb_true_iff in Hx as [? ?]
  | Hx : is_true (_ && _) |- _ => apply andb_true_iff in Hx as [? ?]
  | Hx : (_ <? _) = true |- _ => apply N.ltb_lt in Hx
  | Hx : is_true (_ <? _) |- _ => apply N.ltb_lt in Hx
  end.

Ltac sr_inst_rw H :=
  match type of H with state_rel _ _ _ ?s ?t =>
  repeat first
    [ rewrite <- (state_rel_get_fp_var _ _ _ s t _ H)
    | match goal with |- context [get_var ?n t] => rewrite (sr_get_var _ _ _ s t n H) by lia end
    | match goal with |- context [FLOOKUP (regs t) ?n] => rewrite (state_rel_regs _ _ _ s t n H) by lia end
    | match goal with |- context [word_exp t (wordLang.Op asm.Add [wordLang.Var ?ad; wordLang.Const ?w])] =>
        rewrite (sr_exp_addr _ _ _ s t ad w H) by lia end ]
  end.

Ltac sr_sv H :=
  repeat first [ apply state_rel_set_fp_var | apply state_rel_set_var; split; [|lia] ]; exact H.

Ltac sr_fin H He :=
  stk_split He; try discriminate He; injection He as <-;
  eexists; (split; [reflexivity|sr_sv H]).

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_inst" *)
Theorem state_rel_inst : forall jump off k s t (i : asm.inst a) s',
  state_rel jump off k s t /\ reg_bound_inst i k /\ inst i s = SOME s' ->
  exists t', inst i t = SOME t' /\ state_rel jump off k s' t'.
Proof.
  intros jump off k s t i s' (H & Hb & He).
  destruct i as [|r w|x|m r [ad w]|x]; cbn [reg_bound_inst] in Hb; unfold is_true in Hb; ltb_facts.
  - cbn [inst] in He; injection He as <-; exists t; split; [reflexivity|exact H].
  - cbn [inst assign word_exp] in He |- *. sr_fin H He.
  - destruct x as [bop r1 r2 ri|sh r1 r2 ri|r1 r2 r3|r1 r2 r3 r4|r1 r2 r3 r4 r5|r1 r2 r3 r4|r1 r2 r3 r4|r1 r2 r3 r4];
      cbn [reg_bound_inst] in Hb; ltb_facts; cbn [inst] in He |- *.
    + destruct (bool_decide (bop = asm.Or) && bool_decide (ri = Reg r2))%bool eqn:Eb.
      * sr_inst_rw H. sr_fin H He.
      * unfold assign in *.
        destruct (word_exp s (wordLang.Op bop [wordLang.Var r2;
                    match ri with Reg r3 => wordLang.Var r3 | Imm w => wordLang.Const w end])) as [v|] eqn:Ew;
          [|discriminate He].
        rewrite (state_rel_word_exp jump off k t s _ v); [sr_fin H He|].
        split; [exact H|split; [|exact Ew]].
        destruct ri as [r3|w]; cbn [reg_bound_exp EVERY]; ltb_facts;
          rewrite ?(proj2 (N.ltb_lt _ _)) by lia; reflexivity.
    + unfold assign in *.
      destruct (word_exp s (wordLang.Shift sh (wordLang.Var r2)
                  match ri with Reg r3 => wordLang.Var r3 | Imm w => wordLang.Const w end)) as [v|] eqn:Ew;
        [|discriminate He].
      rewrite (state_rel_word_exp jump off k t s _ v); [sr_fin H He|].
      split; [exact H|split; [|exact Ew]].
      destruct ri as [r3|w]; cbn [reg_bound_exp]; ltb_facts;
        rewrite ?(proj2 (N.ltb_lt _ _)) by lia; reflexivity.
    + cbn [get_vars] in He |- *. sr_inst_rw H. sr_fin H He.
    + cbn [get_vars] in He |- *. sr_inst_rw H. sr_fin H He.
    + cbn [get_vars] in He |- *. sr_inst_rw H. sr_fin H He.
    + cbn [get_vars] in He |- *. sr_inst_rw H. sr_fin H He.
    + cbn [get_vars] in He |- *. sr_inst_rw H. sr_fin H He.
    + cbn [get_vars] in He |- *. sr_inst_rw H. sr_fin H He.
  - destruct m; cbn [inst] in He |- *; sr_inst_rw H; try discriminate He.
    + destruct (word_exp s (wordLang.Op asm.Add [wordLang.Var ad; wordLang.Const w])) as [x|]; [|discriminate He].
      destruct (mem_load x s) as [v|] eqn:Em; [|discriminate He].
      rewrite (state_rel_mem_load_imp _ _ _ _ _ _ _ (conj H Em)). sr_fin H He.
    + destruct (word_exp s (wordLang.Op asm.Add [wordLang.Var ad; wordLang.Const w])) as [x|]; [|discriminate He].
      destruct (wordSem.mem_load_byte_aux (stackSem.memory s) (mdomain s) (be s) x) as [v|] eqn:Em;
        [|discriminate He].
      rewrite (mem_load_byte_aux_IMP _ _ _ _ _ _ _ (conj H Em)). sr_fin H He.
    + destruct (word_exp s (wordLang.Op asm.Add [wordLang.Var ad; wordLang.Const w])) as [x|]; [|discriminate He].
      destruct (wordSem.mem_load_32 (stackSem.memory s) (mdomain s) (be s) x) as [v|] eqn:Em;
        [|discriminate He].
      rewrite (mem_load_32_IMP _ _ _ _ _ _ _ (conj H Em)). sr_fin H He.
    + destruct (word_exp s (wordLang.Op asm.Add [wordLang.Var ad; wordLang.Const w])) as [x|]; [|discriminate He].
      destruct (get_var r s) as [v|]; [|discriminate He].
      destruct (mem_store x v s) as [s1|] eqn:Es; [|discriminate He]. injection He as <-.
      assert (Hx : x IN mdomain s) by (unfold mem_store in Es; destruct (classical_dec _); [assumption|discriminate]).
      destruct (state_rel_read _ _ _ _ _ _ (conj H Hx)) as [Hxt _].
      assert (Et : mem_store x v t = SOME (set_memory ((x =+ v) (stackSem.memory t)) t))
        by (unfold mem_store; destruct (classical_dec _); [reflexivity|contradiction]).
      rewrite Et. eexists; split; [reflexivity|].
      exact (state_rel_mem_store jump off k s t x v _ _ (conj H (conj Es Et))).
    + destruct (word_exp s (wordLang.Op asm.Add [wordLang.Var ad; wordLang.Const w])) as [x|]; [|discriminate He].
      destruct (get_var r s) as [[v|]|]; try discriminate He.
      destruct (wordSem.mem_store_byte_aux (stackSem.memory s) (mdomain s) (be s) x (w2w v)) as [m1|] eqn:Es;
        [|discriminate He]. injection He as <-.
      destruct (state_rel_mem_store_byte_aux _ _ _ _ _ _ _ _ (conj H Es)) as (y & Ey & Hy).
      rewrite Ey. eexists; split; [reflexivity|exact Hy].
    + destruct (word_exp s (wordLang.Op asm.Add [wordLang.Var ad; wordLang.Const w])) as [x|]; [|discriminate He].
      destruct (get_var r s) as [[v|]|]; try discriminate He.
      destruct (wordSem.mem_store_32 (stackSem.memory s) (mdomain s) (be s) x (w2w v)) as [m1|] eqn:Es;
        [|discriminate He]. injection He as <-.
      destruct (state_rel_mem_store_32 _ _ _ _ _ _ _ _ (conj H Es)) as (y & Ey & Hy).
      rewrite Ey. eexists; split; [reflexivity|exact Hy].
  - destruct x; cbn [inst reg_bound_inst] in He, Hb |- *; ltb_facts; sr_inst_rw H; sr_fin H He.
Qed.

End Batch3.


(** ** Galette-only: small evaluation lemmas *)

Lemma bd_false (P : Prop) {d : Decision P} : ~ P -> bool_decide P = false.
Proof. intros H; unfold bool_decide; destruct (decide P); [contradiction|reflexivity]. Qed.

Section EvalHelpers.
Context {a : N} {c ffi_t : Type}.
Implicit Types X Y : state a c ffi_t.
Local Open Scope word_scope.

Lemma ev_inst (i : asm.inst a) X :
  evaluate (Inst i, X) = match inst i X with SOME s1 => (NONE, s1) | NONE => (SOME Error, X) end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma ev_inst_some (i : asm.inst a) X Y : inst i X = SOME Y -> evaluate (Inst i, X) = (NONE, Y).
Proof. intros H; rewrite ev_inst, H; reflexivity. Qed.

Lemma ev_seq (p1 p2 : prog a) X :
  evaluate (Seq p1 p2, X) =
  let '(res, s1) := evaluate (p1, X) in match res with NONE => evaluate (p2, s1) | _ => (res, s1) end.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 evaluate_def))))))))) p1 p2 X). Qed.

Lemma ev_seq_none (p1 p2 : prog a) X Y :
  evaluate (p1, X) = (NONE, Y) -> evaluate (Seq p1 p2, X) = evaluate (p2, Y).
Proof. intros H; rewrite ev_seq, H; reflexivity. Qed.

Lemma ev_seq_some (p1 p2 : prog a) X Y r :
  evaluate (p1, X) = (SOME r, Y) -> evaluate (Seq p1 p2, X) = (SOME r, Y).
Proof. intros H; rewrite ev_seq, H; reflexivity. Qed.

Lemma ev_skip X : evaluate (Skip, X) = (NONE, X).
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma ev_if cmp0 r1 ri (c1 c2 : prog a) X :
  evaluate (If cmp0 r1 ri c1 c2, X) =
  match get_var r1 X, get_var_imm ri X with
  | SOME x, SOME y =>
      match wordSem.word_cmp cmp0 x y with
      | SOME true => evaluate (c1, X)
      | SOME false => evaluate (c2, X)
      | NONE => (SOME Error, X)
      end
  | _, _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma ev_halt v X :
  evaluate (stackLang.Halt v, X) =
  match get_var v X with SOME w => (SOME (Halt w), empty_env X) | NONE => (SOME Error, X) end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma word_op_add2 (w1 w2 : word a) : wordLang.word_op asm.Add [w1; w2] = Some (w1 + w2).
Proof. cbn. rewrite (proj1 WORD_ADD_0). reflexivity. Qed.

Lemma inst_binop_imm op r1 r2 (v w : word a) X :
  op <> asm.Or -> FLOOKUP (regs X) r2 = SOME (Word w) ->
  inst (Arith (Binop op r1 r2 (Imm v))) X =
  option_map (fun w' => set_var r1 (Word w') X) (wordLang.word_op op [w; v]).
Proof.
  intros Hop Hr. cbn [inst]. replace (bool_decide (op = asm.Or)) with false
    by (symmetry; apply bd_false; exact Hop).
  cbn [andb]. unfold assign. cbn [word_exp MAP EVERY]. rewrite Hr. cbn [IS_SOME andb MAP THE].
  destruct (wordLang.word_op op [w; v]); reflexivity.
Qed.

Lemma inst_binop_reg op r1 r2 r3 (w v : word a) X :
  op <> asm.Or -> FLOOKUP (regs X) r2 = SOME (Word w) -> FLOOKUP (regs X) r3 = SOME (Word v) ->
  inst (Arith (Binop op r1 r2 (Reg r3))) X =
  option_map (fun w' => set_var r1 (Word w') X) (wordLang.word_op op [w; v]).
Proof.
  intros Hop Hr Hr3. cbn [inst]. replace (bool_decide (op = asm.Or)) with false
    by (symmetry; apply bd_false; exact Hop).
  cbn [andb]. unfold assign. cbn [word_exp MAP EVERY]. rewrite Hr, Hr3. cbn [IS_SOME andb MAP THE].
  destruct (wordLang.word_op op [w; v]); reflexivity.
Qed.

Lemma inst_add_imm r1 r2 (v w : word a) X :
  FLOOKUP (regs X) r2 = SOME (Word w) ->
  inst (Arith (Binop asm.Add r1 r2 (Imm v))) X = SOME (set_var r1 (Word (w + v)) X).
Proof. intros H; rewrite (inst_binop_imm asm.Add r1 r2 v w X ltac:(discriminate) H), word_op_add2; reflexivity. Qed.

Lemma inst_sub_imm r1 r2 (v w : word a) X :
  FLOOKUP (regs X) r2 = SOME (Word w) ->
  inst (Arith (Binop asm.Sub r1 r2 (Imm v))) X = SOME (set_var r1 (Word (w - v)) X).
Proof. intros H; rewrite (inst_binop_imm asm.Sub r1 r2 v w X ltac:(discriminate) H); reflexivity. Qed.

Lemma inst_add_reg r1 r2 r3 (w v : word a) X :
  FLOOKUP (regs X) r2 = SOME (Word w) -> FLOOKUP (regs X) r3 = SOME (Word v) ->
  inst (Arith (Binop asm.Add r1 r2 (Reg r3))) X = SOME (set_var r1 (Word (w + v)) X).
Proof. intros H H3; rewrite (inst_binop_reg asm.Add r1 r2 r3 w v X ltac:(discriminate) H H3), word_op_add2; reflexivity. Qed.

Lemma inst_sub_reg r1 r2 r3 (w v : word a) X :
  FLOOKUP (regs X) r2 = SOME (Word w) -> FLOOKUP (regs X) r3 = SOME (Word v) ->
  inst (Arith (Binop asm.Sub r1 r2 (Reg r3))) X = SOME (set_var r1 (Word (w - v)) X).
Proof. intros H H3; rewrite (inst_binop_reg asm.Sub r1 r2 r3 w v X ltac:(discriminate) H H3); reflexivity. Qed.

Lemma inst_move r1 r2 v X :
  FLOOKUP (regs X) r2 = SOME v ->
  inst (Arith (Binop asm.Or r1 r2 (Reg r2))) X = SOME (set_var r1 v X).
Proof.
  intros H. cbn [inst]. rewrite (proj2 (bool_decide_spec (asm.Or = asm.Or)) eq_refl),
    (proj2 (bool_decide_spec (@Reg a r2 = Reg r2)) eq_refl). cbn [andb]. rewrite H; reflexivity.
Qed.

Lemma inst_const r (w : word a) X : inst (asm.Const r w) X = SOME (set_var r (Word w) X).
Proof. reflexivity. Qed.

Lemma inst_shift_imm sh r1 r2 (v w w' : word a) X :
  FLOOKUP (regs X) r2 = SOME (Word w) -> wordLang.word_sh sh w (w2n v) = Some w' ->
  inst (Arith (Shift sh r1 r2 (Imm v))) X = SOME (set_var r1 (Word w') X).
Proof. intros H Hs. cbn [inst]. unfold assign. cbn [word_exp]. rewrite H, Hs. reflexivity. Qed.

Lemma inst_load r ad (off b : word a) v X :
  FLOOKUP (regs X) ad = SOME (Word b) -> mem_load (b + off) X = SOME v ->
  inst (Mem Load r (Addr ad off)) X = SOME (set_var r v X).
Proof.
  intros H Hm. cbn [inst word_exp MAP EVERY]. rewrite H. cbn [IS_SOME andb MAP THE].
  rewrite word_op_add2, Hm. reflexivity.
Qed.

Lemma inst_store r ad (off b : word a) v X :
  FLOOKUP (regs X) ad = SOME (Word b) -> FLOOKUP (regs X) r = SOME v -> (b + off) IN mdomain X ->
  inst (Mem Store r (Addr ad off)) X = SOME (set_memory (((b + off) =+ v) (stackSem.memory X)) X).
Proof.
  intros H Hr Hd. cbn [inst word_exp MAP EVERY]. rewrite H. cbn [IS_SOME andb MAP THE].
  rewrite word_op_add2. unfold get_var; rewrite Hr. unfold mem_store.
  destruct (classical_dec _); [reflexivity|contradiction].
Qed.

Lemma set_var_regs r v X : regs (set_var r v X) = regs X |+ (r, v).
Proof. reflexivity. Qed.

Lemma FLOOKUP_set_var_same r v X : FLOOKUP (regs (set_var r v X)) r = SOME v.
Proof. rewrite set_var_regs, FLOOKUP_UPDATE; destruct (decide (r = r)); congruence. Qed.

Lemma FLOOKUP_set_var_other r r' v X : r <> r' -> FLOOKUP (regs (set_var r v X)) r' = FLOOKUP (regs X) r'.
Proof. intros H; rewrite set_var_regs, FLOOKUP_UPDATE; destruct (decide (r = r')); congruence. Qed.

End EvalHelpers.

Section Batch4.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Local Open Scope word_scope.

Lemma LENGTH_LUPDATE_N {A} (v : A) : forall l n, LENGTH (LUPDATE v n l) = LENGTH l.
Proof.
  induction l as [|x l IH]; intros n; [reflexivity|]. cbn [LUPDATE].
  destruct (n =? 0); cbn [LENGTH]; [reflexivity|rewrite IH; reflexivity].
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "stack_write" *)
Theorem stack_write : forall {B} (stack0 : list B) (base : word a) p m d (ad : N) v,
  STAR (word_list base stack0) p (fun2set (m, d)) /\ (ad < LENGTH stack0)%N ->
  STAR (word_list base (LUPDATE v ad stack0)) p
    (fun2set (((base + bytes_in_word * n2w ad) =+ v) m, d)).
Proof.
  intros B stack0; induction stack0 as [|x xs IH]; intros base p m d ad v [H Hl];
    [cbn in Hl; lia|].
  rewrite LENGTH_cons_N in Hl. cbn [word_list] in H |- *.
  destruct (N.eq_dec ad 0) as [->|Hn].
  - cbn [LUPDATE N.eqb word_list]. rewrite <- STAR_ASSOC in H |- *.
    replace (base + bytes_in_word * n2w 0) with base by word_ring.
    exact (sep_write _ _ _ _ _ _ H).
  - replace (LUPDATE v ad (x :: xs)) with (x :: LUPDATE v (ad - 1)%N xs)
      by (cbn [LUPDATE]; destruct (N.eqb_spec ad 0); [lia|]; f_equal; f_equal; lia).
    cbn [word_list]. rewrite <- STAR_ASSOC, STAR_swap_l in H |- *.
    replace (base + bytes_in_word * n2w ad) with ((base + bytes_in_word) + bytes_in_word * n2w (ad - 1)%N).
    + apply IH. split; [exact H|lia].
    + replace ad with (ad - 1 + 1)%N at 2 by lia. rewrite <- word_add_n2w. word_ring.
Qed.

Lemma sr_mem_L (M W1 W2 S L : (word a * word_loc a -> Prop) -> Prop) :
  STAR (STAR (STAR (STAR M W1) W2) S) L = STAR L (STAR (STAR (STAR M W1) W2) S).
Proof. apply STAR_COMM. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "state_rel_stack_store" *)
Theorem state_rel_stack_store : forall jump off k s t st b n ad x,
  state_rel jump off k s t /\ st = stack s /\
  FLOOKUP (regs t) k = SOME (Word b) /\
  (stack_space s + n < LENGTH st)%N /\
  b + bytes_in_word * n2w n = ad ->
  state_rel jump off k (set_stack (LUPDATE x (n + stack_space s) st) s)
    (set_memory ((ad =+ x) (stackSem.memory t)) t).
Proof.
  intros jump off k s t st b n ad x (H & -> & Hb & Hn & <-).
  unfold state_rel in *; cbv zeta in *; stk_fields.
  destruct_ands. rewrite !LENGTH_LUPDATE_N. repeat (split; [assumption|]).
  destruct (FLOOKUP (regs t) (k + 1)%N) as [[base|]|]; try contradiction.
  destruct_ands. repeat (split; [assumption|]).
  match goal with H1 : FLOOKUP (regs t) k = _, H2 : FLOOKUP (regs t) k = _ |- _ =>
    rewrite H1 in H2; injection H2 as <- end.
  rewrite sr_mem_L in *.
  replace (base + bytes_in_word * n2w (stack_space s) + bytes_in_word * n2w n)
    with (base + bytes_in_word * n2w (n + stack_space s)%N)
    by (rewrite <- word_add_n2w; word_ring).
  apply stack_write; split; [assumption|lia].
Qed.

Lemma word_offset_add n m : (stack_remove.word_offset (n + m)%N : word a) =
  stack_remove.word_offset n + stack_remove.word_offset m.
Proof. rewrite !word_offset_eq, <- word_add_n2w. word_ring. Qed.

Lemma regs_update_twice (f : fmap N (word_loc a)) r v1 v2 : (f |+ (r, v1)) |+ (r, v2) = f |+ (r, v2).
Proof. apply fmap_ext; intros x; rewrite !FLOOKUP_UPDATE; destruct (decide (r = x)); reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "evaluate_upshift" *)
Theorem evaluate_upshift : forall r n (st : state a c ffi_t) w,
  FLOOKUP (regs st) r = SOME (Word w) ->
  evaluate (stack_remove.upshift r n, st) =
    (NONE, set_regs (regs st |+ (r, Word (w + stack_remove.word_offset n))) st).
Proof.
  intros r n. induction n as [n IH] using (well_founded_induction (N.lt_wf_0)).
  intros st w Hr. rewrite stack_remove.upshift_def.
  destruct (N.leb_spec n stack_remove.max_stack_alloc) as [Hle|Hgt].
  - rewrite (ev_inst_some _ _ _ (inst_add_imm _ _ _ _ _ Hr)). reflexivity.
  - rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_add_imm _ _ _ _ _ Hr))).
    rewrite (IH (n - stack_remove.max_stack_alloc)%N ltac:(unfold stack_remove.max_stack_alloc in *; lia)
               _ (w + stack_remove.word_offset stack_remove.max_stack_alloc)
               (FLOOKUP_set_var_same _ _ _)).
    unfold set_var; cbn [regs set_regs]. rewrite regs_update_twice.
    replace (w + stack_remove.word_offset stack_remove.max_stack_alloc +
             stack_remove.word_offset (n - stack_remove.max_stack_alloc)%N)
      with (w + stack_remove.word_offset n); [reflexivity|].
    rewrite <- WORD_ADD_ASSOC, <- word_offset_add. f_equal. f_equal. lia.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "evaluate_downshift" *)
Theorem evaluate_downshift : forall r n (st : state a c ffi_t) w,
  FLOOKUP (regs st) r = SOME (Word w) ->
  evaluate (stack_remove.downshift r n, st) =
    (NONE, set_regs (regs st |+ (r, Word (w - stack_remove.word_offset n))) st).
Proof.
  intros r n. induction n as [n IH] using (well_founded_induction (N.lt_wf_0)).
  intros st w Hr. rewrite stack_remove.downshift_def.
  destruct (N.leb_spec n stack_remove.max_stack_alloc) as [Hle|Hgt].
  - rewrite (ev_inst_some _ _ _ (inst_sub_imm _ _ _ _ _ Hr)). reflexivity.
  - rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_sub_imm _ _ _ _ _ Hr))).
    rewrite (IH (n - stack_remove.max_stack_alloc)%N ltac:(unfold stack_remove.max_stack_alloc in *; lia)
               _ (w - stack_remove.word_offset stack_remove.max_stack_alloc)
               (FLOOKUP_set_var_same _ _ _)).
    unfold set_var; cbn [regs set_regs]. rewrite regs_update_twice.
    replace (w - stack_remove.word_offset stack_remove.max_stack_alloc -
             stack_remove.word_offset (n - stack_remove.max_stack_alloc)%N)
      with (w - stack_remove.word_offset n); [reflexivity|].
    assert (E : (stack_remove.word_offset n : word a) = stack_remove.word_offset stack_remove.max_stack_alloc +
                  stack_remove.word_offset (n - stack_remove.max_stack_alloc)%N)
      by (rewrite <- word_offset_add; f_equal; lia).
    rewrite E. word_ring.
Qed.

End Batch4.


Section Batch5.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.

Lemma ev_jumplower r1 r2 dest (X : state a c ffi_t) :
  evaluate (JumpLower r1 r2 dest, X) =
  match get_var r1 X, get_var r2 X with
  | SOME (Word x), SOME (Word y) =>
      if word_cmp Lower x y then
        match find_code (inl dest) (regs X) (code X) with
        | NONE => (SOME Error, X)
        | SOME prog0 =>
            if (clock X =? 0)%N then (SOME TimeOut, empty_env X) else
              match evaluate (prog0, dec_clock X) with
              | (res, s) => if bad_fun_return res then (SOME Error, s) else (res, s)
              end
        end
      else (NONE, X)
  | _, _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma find_code_inl d (r : fmap N (word_loc a)) (cd : spt (prog a)) : find_code (inl d) r cd = lookup d cd.
Proof. reflexivity. Qed.

Lemma code_set_var r v s : code (set_var r v s) = code s.
Proof. reflexivity. Qed.

Lemma clock_set_var r v s : clock (set_var r v s) = clock s.
Proof. reflexivity. Qed.

Lemma set_stack_space_same s : set_stack_space (stack_space s) s = s.
Proof. destruct s; reflexivity. Qed.

Lemma set_clock_same s : set_clock (clock s) s = s.
Proof. destruct s; reflexivity. Qed.

Lemma good_dimindex_d (Hg : good_dimindex a) :
  w2n (bytes_in_word : word a) = dimindex a DIV 8 /\ 0 < dimindex a DIV 8.
Proof.
  unfold bytes_in_word. rewrite w2n_n2w. destruct Hg as [E|E]; rewrite dimword_pow, E; cbn; lia.
Qed.

(** Galette-only: the arithmetic behind [single_stack_alloc]. *)
Lemma alloc_arith (c0 : word a) ss n len :
  good_dimindex a -> dimindex a DIV 8 * stack_remove.max_stack_alloc <= w2n c0 ->
  w2n c0 + w2n (bytes_in_word : word a) * len < dimword a -> ss <= len -> n <= stack_remove.max_stack_alloc ->
  w2n (c0 + bytes_in_word * n2w ss - stack_remove.word_offset n)%w =
    w2n c0 + dimindex a DIV 8 * ss - dimindex a DIV 8 * n /\
  (is_true (c0 + bytes_in_word * n2w ss - stack_remove.word_offset n <+ c0)%w <-> ss < n).
Proof.
  intros Hg Hc Hl Hss Hn. destruct (good_dimindex_d Hg) as [Hd Hd0].
  rewrite Hd in Hl. set (d := dimindex a DIV 8) in *.
  assert (Hdn : d * n <= d * stack_remove.max_stack_alloc) by (apply N.mul_le_mono_l; exact Hn).
  assert (Hds : d * ss <= d * len) by (apply N.mul_le_mono_l; exact Hss).
  assert (E : (c0 + bytes_in_word * n2w ss - stack_remove.word_offset n)%w =
              n2w (w2n c0 + d * ss - d * n)).
  { unfold stack_remove.word_offset, bytes_in_word. fold d. rewrite <- (n2w_w2n c0) at 1.
    word_Z. rewrite N2Z.inj_sub by lia. rewrite !N2Z.inj_add, !N2Z.inj_mul. apply zcong_eq; ring. }
  assert (Hw : w2n (c0 + bytes_in_word * n2w ss - stack_remove.word_offset n)%w = w2n c0 + d * ss - d * n)
    by (rewrite E, w2n_n2w; apply N.mod_small; lia).
  split; [exact Hw|]. rewrite WORD_LO, Hw. split; intros H.
  - destruct (N.lt_ge_cases ss n) as [|Hge]; [assumption|].
    assert (d * n <= d * ss) by (apply N.mul_le_mono_l; exact Hge). lia.
  - assert (d * ss < d * n) by (apply N.mul_lt_mono_pos_l; lia). lia.
Qed.

Lemma state_rel_set_k jump off k s t ss' (base : word a) :
  state_rel jump off k s t -> FLOOKUP (regs t) (k + 1) = SOME (Word base) ->
  ss' <= LENGTH (stack s) ->
  state_rel jump off k (set_stack_space ss' s)
    (set_var k (Word (base + bytes_in_word * n2w ss')%w) t).
Proof.
  intros H Eb Hss. unfold state_rel, set_var in *; cbv zeta in *; stk_fields.
  rewrite !(FLOOKUP_UPDATE (regs t)).
  destruct (decide (k = k + 2)) as [|_]; [lia|].
  destruct (decide (k = k + 1)) as [|_]; [lia|].
  destruct (decide (k = k)) as [_|]; [|congruence].
  destruct_ands. repeat (split; [assumption|]).
  split; [intros n Hn; rewrite FLOOKUP_UPDATE; destruct (decide (k = n)); [lia|auto]|].
  repeat (split; [assumption|]).
  rewrite Eb in *. destruct_ands. repeat (split; [assumption|]). split; [reflexivity|assumption].
Qed.

Lemma sr_clock jump off k s t : state_rel jump off k s t -> clock t = clock s.
Proof. intros H; unfold state_rel in H; destruct_ands; assumption. Qed.

Lemma sr_ffi jump off k s t : state_rel jump off k s t -> ffi t = ffi s.
Proof. intros H; unfold state_rel in H; destruct_ands; assumption. Qed.

Lemma sr_good jump off k s t : state_rel jump off k s t -> good_dimindex a.
Proof. intros H; unfold state_rel in H; destruct_ands; assumption. Qed.

Lemma sr_use_stack jump off k s t : state_rel jump off k s t -> use_stack s = true.
Proof. intros H; unfold state_rel in H; destruct_ands; assumption. Qed.

Lemma sr_err_lab jump off k s t :
  state_rel jump off k s t -> lookup stack_remove.stack_err_lab (code t) = SOME (stack_remove.halt_inst (n2w 2)).
Proof. intros H; unfold state_rel in H; destruct_ands; assumption. Qed.

Lemma sr_ss jump off k s t : state_rel jump off k s t -> stack_space s <= LENGTH (stack s).
Proof. intros H; unfold state_rel in H; cbv zeta in H; destruct_ands; assumption. Qed.

Lemma ev_halt_inst w (X : state a c ffi_t) :
  evaluate (stack_remove.halt_inst w, X) = (SOME (Halt (Word w)), empty_env (set_var 1 (Word w) X)).
Proof.
  unfold stack_remove.halt_inst. rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_const _ _ _))).
  rewrite ev_halt. unfold get_var. rewrite FLOOKUP_set_var_same. reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "evaluate_single_stack_alloc" *)
Theorem evaluate_single_stack_alloc : forall jump off k s t1 r s2 n,
  state_rel jump off k s t1 /\
  (r, s2) = (if stack_space s <? n then (SOME (Halt (Word (n2w 2))), empty_env s)
             else (NONE, set_stack_space (stack_space s - n) s)) /\
  n <> 0 /\ n <= stack_remove.max_stack_alloc ->
  exists ck, (jump = false -> ck = 0) /\ exists t2,
    evaluate (stack_remove.single_stack_alloc jump k n, set_clock (clock t1 + ck) t1) = (r, t2) /\
    if stack_space s <? n then ffi t2 = ffi s2 else state_rel jump off k s2 t2.
Proof.
  intros jump off k s t1 r s2 n (H & Hr & Hn0 & Hn).
  destruct (state_rel_get_var_k _ _ _ _ _ H) as (c0 & Hk1 & Hc & Hl & Hk & _).
  pose proof (sr_good _ _ _ _ _ H) as Hg. pose proof (sr_ss _ _ _ _ _ H) as Hss.
  destruct (alloc_arith c0 (stack_space s) n (LENGTH (stack s)) Hg Hc Hl Hss Hn) as [_ Hcmp].
  set (cc := (c0 + bytes_in_word * n2w (stack_space s) - stack_remove.word_offset n)%w) in *.
  unfold get_var in Hk, Hk1.
  assert (Hsub : forall ck, inst (Arith (Binop asm.Sub k k (Imm (stack_remove.word_offset n))))
                   (set_clock (clock t1 + ck) t1) = SOME (set_var k (Word cc) (set_clock (clock t1 + ck) t1)))
    by (intros ck; apply inst_sub_imm; exact Hk).
  assert (Hk1' : forall ck, get_var (k + 1) (set_var k (Word cc) (set_clock (clock t1 + ck) t1)) = SOME (Word c0))
    by (intros ck; unfold get_var; rewrite FLOOKUP_set_var_other by lia; exact Hk1).
  assert (Hk' : forall ck, get_var k (set_var k (Word cc) (set_clock (clock t1 + ck) t1)) = SOME (Word cc))
    by (intros ck; unfold get_var; apply FLOOKUP_set_var_same).
  destruct (stack_space s <? n) eqn:Elt; injection Hr as -> ->.
  - apply N.ltb_lt in Elt. assert (Hlo : is_true (cc <+ c0)%w) by (apply Hcmp; exact Elt).
    destruct jump; unfold stack_remove.single_stack_alloc.
    + exists 1. split;[discriminate|]. eexists. split.
      * rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (Hsub 1))), ev_jumplower, Hk1', Hk'.
        cbn [asm.word_cmp]. rewrite Hlo, find_code_inl, code_set_var, code_set_clock, (sr_err_lab _ _ _ _ _ H),
          clock_set_var, clock_set_clock.
        assert (Hc1 : (clock t1 + 1 =? 0) = false) by (apply N.eqb_neq; rewrite N.add_1_r; apply N.neq_succ_0).
        rewrite Hc1.
        rewrite ev_halt_inst. cbn [bad_fun_return]. reflexivity.
      * cbn [ffi empty_env set_var set_stack set_regs dec_clock set_clock]. exact (sr_ffi _ _ _ _ _ H).
    + exists 0. split;[reflexivity|]. eexists. split.
      * rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (Hsub 0))), ev_if, Hk'. cbn [get_var_imm].
        rewrite Hk1'. cbn [wordSem.word_cmp]. rewrite Hlo. rewrite ev_halt_inst. reflexivity.
      * cbn [ffi empty_env set_var set_stack set_regs dec_clock set_clock]. exact (sr_ffi _ _ _ _ _ H).
  - apply N.ltb_ge in Elt.
    assert (Hlo : (cc <+ c0)%w = false) by (apply Bool.not_true_iff_false; intros E; apply Hcmp in E; lia).
    assert (Ecc : cc = (c0 + bytes_in_word * n2w (stack_space s - n))%w).
    { subst cc. rewrite word_offset_eq. replace (stack_space s) with ((stack_space s - n) + n) at 1 by lia.
      rewrite <- word_add_n2w. word_ring. }
    assert (R : state_rel jump off k (set_stack_space (stack_space s - n) s)
                  (set_var k (Word cc) (set_clock (clock t1 + 0) t1))).
    { rewrite N.add_0_r, set_clock_same, Ecc. apply state_rel_set_k; [exact H|exact Hk1|lia]. }
    exists 0. split;[reflexivity|]. destruct jump; unfold stack_remove.single_stack_alloc.
    + eexists. split; [|exact R].
      rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (Hsub 0))), ev_jumplower, Hk1', Hk'.
      cbn [asm.word_cmp]. rewrite Hlo. reflexivity.
    + eexists. split; [|exact R].
      rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (Hsub 0))), ev_if, Hk'. cbn [get_var_imm].
      rewrite Hk1'. cbn [wordSem.word_cmp]. rewrite Hlo, ev_skip. reflexivity.
Qed.

End Batch5.

Section Batch5b.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.

Lemma ev_stackalloc_eq n (X : state a c ffi_t) :
  evaluate (StackAlloc n, X) =
  if negb (use_stack X) then (SOME Error, X) else
  if (stack_space X <? n)%N then (SOME (Halt (Word (n2w 2))), empty_env X) else
    (NONE, set_stack_space (stack_space X - n) X).
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma ev_stackfree_eq n (X : state a c ffi_t) :
  evaluate (StackFree n, X) =
  if negb (use_stack X) then (SOME Error, X) else
  if (LENGTH (stack X) <? stack_space X + n)%N then (SOME Error, empty_env X) else
    (NONE, set_stack_space (stack_space X + n) X).
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma set_stack_space_twice x y s : set_stack_space x (set_stack_space y s) = set_stack_space x s.
Proof. reflexivity. Qed.

Lemma add_clock_seq (p1 p2 : prog a) (X Y Z : state a c ffi_t) ck ck' r :
  evaluate (p1, set_clock (clock X + ck) X) = (NONE, Y) ->
  evaluate (p2, set_clock (ck' + clock Y) Y) = (r, Z) ->
  evaluate (Seq p1 p2, set_clock (clock X + (ck + ck')) X) = (r, Z).
Proof.
  intros E1 E2.
  assert (Hn : (@NONE (result a)) <> SOME TimeOut) by discriminate.
  pose proof (evaluate_add_clock ck' p1 _ NONE Y (conj E1 Hn)) as E3.
  rewrite clock_set_clock, set_clock_set_clock, <- N.add_assoc in E3.
  rewrite (ev_seq_none _ _ _ _ E3), N.add_comm. exact E2.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "evaluate_stack_alloc" *)
Theorem evaluate_stack_alloc : forall off jump k n r s s2 t1,
  evaluate (StackAlloc n, s) = (r, s2) /\ r <> SOME Error /\
  state_rel jump off k s t1 ->
  exists ck, (jump = false -> ck = 0) /\ exists t2,
    evaluate (stack_remove.stack_alloc jump k n, set_clock (ck + clock t1) t1) = (r, t2) /\
    if classical_dec (forall w, r <> SOME (Halt w)) then state_rel jump off k s2 t2 else ffi t2 = ffi s2.
Proof.
  intros off jump k n. induction n as [n IH] using (well_founded_induction N.lt_wf_0).
  intros r s s2 t1 (He & Hr & H).
  rewrite ev_stackalloc_eq, (sr_use_stack _ _ _ _ _ H) in He. cbn [negb] in He.
  rewrite stack_remove.stack_alloc_def.
  destruct (N.eqb_spec n 0) as [->|Hn0].
  - replace (stack_space s <? 0) with false in He by (symmetry; apply N.ltb_ge; lia).
    injection He as <- <-. rewrite N.sub_0_r, set_stack_space_same.
    exists 0; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t1. rewrite N.add_0_l, set_clock_same, ev_skip. split; [reflexivity|].
    destruct (classical_dec _) as [_|Hn]; [exact H|exfalso; apply Hn; intros w; discriminate].
  - destruct (N.leb_spec n stack_remove.max_stack_alloc) as [Hle|Hgt].
    + destruct (evaluate_single_stack_alloc jump off k s t1 r s2 n (conj H (conj (eq_sym He) (conj Hn0 Hle))))
        as (ck & Tax & t2 & E & P).
      exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. rewrite N.add_comm. split; [exact E|].
      destruct (stack_space s <? n); injection He as <- <-.
      * destruct (classical_dec _) as [Hw|_]; [exfalso; exact (Hw _ eq_refl)|exact P].
      * destruct (classical_dec _) as [_|Hn]; [exact P|exfalso; apply Hn; intros w; discriminate].
    + assert (Hm0 : stack_remove.max_stack_alloc <> 0) by (unfold stack_remove.max_stack_alloc; lia).
      destruct (stack_space s <? stack_remove.max_stack_alloc) eqn:Elt.
      * assert (Eq : ((SOME (Halt (Word (n2w 2))), empty_env s) : option (result a) * state a c ffi_t) =
                     (if stack_space s <? stack_remove.max_stack_alloc then (SOME (Halt (Word (n2w 2))), empty_env s)
                      else (NONE, set_stack_space (stack_space s - stack_remove.max_stack_alloc) s)))
          by (rewrite Elt; reflexivity).
        destruct (evaluate_single_stack_alloc jump off k s t1 _ _ stack_remove.max_stack_alloc
                    (conj H (conj Eq (conj Hm0 (N.le_refl _))))) as (ck & Tax & t2 & E & P).
        rewrite Elt in P.
        apply N.ltb_lt in Elt.
        replace (stack_space s <? n) with true in He by (symmetry; apply N.ltb_lt; lia).
        injection He as <- <-. exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split.
        -- rewrite N.add_comm. exact (ev_seq_some _ _ _ _ _ E).
        -- destruct (classical_dec _) as [Hw|_]; [exfalso; exact (Hw _ eq_refl)|exact P].
      * assert (Eq : ((NONE, set_stack_space (stack_space s - stack_remove.max_stack_alloc) s)
                       : option (result a) * state a c ffi_t) =
                     (if stack_space s <? stack_remove.max_stack_alloc then (SOME (Halt (Word (n2w 2))), empty_env s)
                      else (NONE, set_stack_space (stack_space s - stack_remove.max_stack_alloc) s)))
          by (rewrite Elt; reflexivity).
        destruct (evaluate_single_stack_alloc jump off k s t1 _ _ stack_remove.max_stack_alloc
                    (conj H (conj Eq (conj Hm0 (N.le_refl _))))) as (ck & Tax & t2 & E & P).
        rewrite Elt in P.
        apply N.ltb_ge in Elt.
        assert (He' : exists s2', evaluate (StackAlloc (n - stack_remove.max_stack_alloc),
                                set_stack_space (stack_space s - stack_remove.max_stack_alloc) s) = (r, s2') /\
                      ffi s2' = ffi s2 /\ ((forall w, r <> SOME (Halt w)) -> s2' = s2)).
        { rewrite ev_stackalloc_eq. cbn [use_stack stack_space set_stack_space].
          rewrite (sr_use_stack _ _ _ _ _ H). cbn [negb].
          destruct (stack_space s <? n) eqn:Eln; [apply N.ltb_lt in Eln|apply N.ltb_ge in Eln].
          - replace (stack_space s - stack_remove.max_stack_alloc <? n - stack_remove.max_stack_alloc)
              with true by (symmetry; apply N.ltb_lt; lia).
            injection He as <- <-. eexists; split; [reflexivity|split; [reflexivity|]].
            intros Hw; exfalso; exact (Hw _ eq_refl).
          - replace (stack_space s - stack_remove.max_stack_alloc <? n - stack_remove.max_stack_alloc)
              with false by (symmetry; apply N.ltb_ge; lia).
            injection He as <- <-. eexists; split; [reflexivity|].
            assert (Ess : stack_space s - stack_remove.max_stack_alloc - (n - stack_remove.max_stack_alloc) =
                          stack_space s - n) by lia.
            rewrite Ess. split; reflexivity. }
        destruct He' as (s2' & He' & Hf & Hs2).
        destruct (IH (n - stack_remove.max_stack_alloc) ltac:(lia) r _ s2' t2 (conj He' (conj Hr P)))
          as (ck' & Tax2 & t3 & E' & P').
        exists (ck + ck'); split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t3. split.
        -- rewrite N.add_comm. exact (add_clock_seq _ _ _ _ _ _ _ _ E E').
        -- destruct (classical_dec _) as [Hw|Hw]; [rewrite <- (Hs2 Hw); exact P'|rewrite <- Hf; exact P'].
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "evaluate_single_stack_free" *)
Theorem evaluate_single_stack_free : forall jump off k s t1 r s2 n,
  state_rel jump off k s t1 /\
  (r, s2) = (NONE, set_stack_space (stack_space s + n) s) /\
  ~ (LENGTH (stack s) < stack_space s + n) /\
  n <> 0 /\ n <= stack_remove.max_stack_alloc ->
  exists ck, (jump = false -> ck = 0) /\ exists t2,
    evaluate (stack_remove.single_stack_free k n, set_clock (clock t1 + ck) t1) = (r, t2) /\
    state_rel jump off k s2 t2.
Proof.
  intros jump off k s t1 r s2 n (H & Hr & Hl & Hn0 & Hn). injection Hr as -> ->.
  destruct (state_rel_get_var_k _ _ _ _ _ H) as (c0 & Hk1 & Hc & Hlen & Hk & _).
  unfold get_var in Hk, Hk1.
  exists 0. split;[reflexivity|]. eexists. split.
  - unfold stack_remove.single_stack_free. rewrite N.add_0_r, set_clock_same.
    apply ev_inst_some, inst_add_imm. exact Hk.
  - replace (c0 + bytes_in_word * n2w (stack_space s) + stack_remove.word_offset n)%w
      with (c0 + bytes_in_word * n2w (stack_space s + n))%w
      by (rewrite word_offset_eq, <- word_add_n2w; word_ring).
    apply state_rel_set_k; [exact H|exact Hk1|lia].
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "evaluate_stack_free" *)
Theorem evaluate_stack_free : forall jump off k n r s s2 t1,
  evaluate (StackFree n, s) = (r, s2) /\ r <> SOME Error /\
  state_rel jump off k s t1 ->
  exists ck, (jump = false -> ck = 0) /\ exists t2,
    evaluate (stack_remove.stack_free k n, set_clock (ck + clock t1) t1) = (r, t2) /\
    state_rel jump off k s2 t2.
Proof.
  intros jump off k n. induction n as [n IH] using (well_founded_induction N.lt_wf_0).
  intros r s s2 t1 (He & Hr & H).
  rewrite ev_stackfree_eq, (sr_use_stack _ _ _ _ _ H) in He. cbn [negb] in He.
  destruct (LENGTH (stack s) <? stack_space s + n) eqn:El; [injection He as <- <-; congruence|].
  apply N.ltb_ge in El. injection He as <- <-.
  rewrite stack_remove.stack_free_def.
  destruct (N.eqb_spec n 0) as [->|Hn0].
  - rewrite N.add_0_r, set_stack_space_same. exists 0; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t1.
    rewrite N.add_0_l, set_clock_same, ev_skip. split; [reflexivity|exact H].
  - assert (El' : ~ (LENGTH (stack s) < stack_space s + n)) by lia.
    destruct (N.leb_spec n stack_remove.max_stack_alloc) as [Hle|Hgt].
    + destruct (evaluate_single_stack_free jump off k s t1 NONE _ n
                  (conj H (conj eq_refl (conj El' (conj Hn0 Hle))))) as (ck & Tax & t2 & E & P).
      exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. rewrite N.add_comm. split; [exact E|exact P].
    + assert (Hm0 : stack_remove.max_stack_alloc <> 0) by (unfold stack_remove.max_stack_alloc; lia).
      assert (El2 : ~ (LENGTH (stack s) < stack_space s + stack_remove.max_stack_alloc)) by lia.
      destruct (evaluate_single_stack_free jump off k s t1 NONE _ stack_remove.max_stack_alloc
                  (conj H (conj eq_refl (conj El2 (conj Hm0 (N.le_refl _)))))) as (ck & Tax & t2 & E & P).
      assert (He' : evaluate (StackFree (n - stack_remove.max_stack_alloc),
                              set_stack_space (stack_space s + stack_remove.max_stack_alloc) s) =
                    (NONE, set_stack_space (stack_space s + n) s)).
      { rewrite ev_stackfree_eq. cbn [use_stack stack_space set_stack_space stack].
        rewrite (sr_use_stack _ _ _ _ _ H). cbn [negb].
        replace (LENGTH (stack s) <? stack_space s + stack_remove.max_stack_alloc + (n - stack_remove.max_stack_alloc))
          with false by (symmetry; apply N.ltb_ge; lia).
        f_equal. rewrite set_stack_space_twice. f_equal. lia. }
      destruct (IH (n - stack_remove.max_stack_alloc) ltac:(lia) NONE _ _ t2 (conj He' (conj Hr P)))
        as (ck' & Tax2 & t3 & E' & P').
      exists (ck + ck'); split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t3. split; [|exact P'].
      rewrite N.add_comm. exact (add_clock_seq _ _ _ _ _ _ _ _ E E').
Qed.

End Batch5b.
