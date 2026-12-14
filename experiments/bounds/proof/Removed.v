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

From Candidate Require Import RemovedBase.
Ltac wring := word_Z; rewrite ?N2Z.inj_add, ?N2Z.inj_mul; cbn [Z.of_N]; apply zcong_eq; ring.

Section StoreHelpers.
Context {a : N}.

Lemma EL_map_N {A B} `{Inhabited A} `{Inhabited B} (f : A -> B) : forall (l : list A) i,
  i < LENGTH l -> EL i (MAP f l) = f (EL i l).
Proof.
  induction l as [|x l IH]; intros i Hi; [cbn in Hi; lia|].
  destruct (N.eq_dec i 0) as [->|Hn]; [reflexivity|].
  replace i with (SUC (i - 1)) by (lia). cbn [map]. rewrite !EL_SUC. cbn [TL].
  apply IH. rewrite LENGTH_cons_N in Hi. lia.
Qed.

Lemma INDEX_FIND_In {A} `{EqDecision A} `{Inhabited A} (x : A) : forall l i0, In x l ->
  exists i, INDEX_FIND i0 (fun n => bool_decide (n = x)) l = Some (i0 + i, x) /\
            i < LENGTH l /\ EL i l = x /\ (forall j, j < i -> EL j l <> x).
Proof.
  induction l as [|y l IH]; intros i0 Hin; [destruct Hin|].
  cbn [INDEX_FIND]. destruct (bool_decide (y = x)) eqn:E.
  - apply bool_decide_spec in E; subst y. exists 0. rewrite N.add_0_r. repeat split; [rewrite LENGTH_cons_N; lia|].
    intros j Hj; lia.
  - assert (Hy : y <> x) by (intros ->; rewrite (proj2 (bool_decide_spec (x = x)) eq_refl) in E; discriminate).
    destruct Hin as [->|Hin]; [contradiction|].
    destruct (IH (SUC i0) Hin) as (i & Ei & Hi & Hel & Hlt).
    exists (SUC i). split; [rewrite Ei; f_equal; f_equal; lia|].
    split; [rewrite LENGTH_cons_N; lia|]. split; [rewrite EL_SUC; exact Hel|].
    intros j Hj. destruct (N.eq_dec j 0) as [->|Hj0]; [exact Hy|].
    replace j with (SUC (j - 1)) by (lia). rewrite EL_SUC. apply Hlt. lia.
Qed.

Lemma store_list_distinct : ALL_DISTINCT stack_remove.store_list = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ALL_DISTINCT_EL {A} `{EqDecision A} `{Inhabited A} : forall (l : list A) i j,
  ALL_DISTINCT l = true -> i < LENGTH l -> j < LENGTH l -> EL i l = EL j l -> i = j.
Proof.
  induction l as [|x l IH]; intros i j Hd Hi Hj E; [cbn in Hi; lia|].
  cbn [ALL_DISTINCT] in Hd. apply andb_true_iff in Hd as [Hx Hd]. rewrite LENGTH_cons_N in Hi, Hj.
  assert (Hmem : forall k, k < LENGTH l -> EL k l <> x).
  { intros k Hk Ek. apply negb_true_iff in Hx. rewrite <- Ek in Hx.
    assert (Hin : In (EL k l) l) by (rewrite EL_nth by exact Hk; apply nth_In; rewrite LENGTH_length in Hk; lia).
    apply MEM_In in Hin. rewrite Hin in Hx; discriminate. }
  destruct (N.eq_dec i 0) as [->|Hi0]; destruct (N.eq_dec j 0) as [->|Hj0]; [reflexivity| | |].
  - replace j with (SUC (j - 1)) in E by (lia). rewrite EL_SUC in E. cbn [TL] in E.
    exfalso; apply (Hmem (j - 1)); [lia|symmetry; exact E].
  - replace i with (SUC (i - 1)) in E by (lia). rewrite EL_SUC in E. cbn [TL] in E.
    exfalso; apply (Hmem (i - 1)); [lia|exact E].
  - replace i with (SUC (i - 1)) in E by (lia). replace j with (SUC (j - 1)) in E by (lia).
    rewrite !EL_SUC in E. cbn [TL] in E. assert (i - 1 = j - 1) by (apply IH; auto; lia). lia.
Qed.

Lemma store_pos_MEM name : MEM name stack_remove.store_list = true ->
  exists i, stack_remove.store_pos name = i + 1 /\ i < LENGTH stack_remove.store_list /\
            EL i stack_remove.store_list = name.
Proof.
  intros H. apply MEM_In in H. destruct (INDEX_FIND_In name _ 0 H) as (i & Ei & Hi & Hel & _).
  exists i. unfold stack_remove.store_pos. rewrite Ei. auto.
Qed.

Lemma store_offset_pos name i : stack_remove.store_pos name = i + 1 ->
  (stack_remove.store_offset name : word a) = (word_2comp (bytes_in_word * n2w (i + 1)))%w.
Proof. intros E. unfold stack_remove.store_offset. rewrite E, word_offset_eq. wring. Qed.

Lemma word_list_rev_read {B} `{Inhabited B} : forall (xs : list B) (base : word a) p m d i,
  STAR (word_list_rev base xs) p (fun2set (m, d)) -> i < LENGTH xs ->
  m (base - bytes_in_word * n2w (i + 1))%w = EL i xs /\ (base - bytes_in_word * n2w (i + 1))%w IN d.
Proof.
  induction xs as [|x xs IH]; intros base p m d i Hs Hi; [cbn in Hi; lia|].
  rewrite LENGTH_cons_N in Hi. cbn [word_list_rev] in Hs. rewrite <- STAR_ASSOC in Hs.
  destruct (N.eq_dec i 0) as [->|Hi0].
  - replace (base - bytes_in_word * n2w (0 + 1))%w with (base - bytes_in_word)%w by wring.
    exact (sep_read _ _ _ _ _ Hs).
  - rewrite STAR_swap_l in Hs. destruct (IH _ _ _ _ (i - 1) Hs ltac:(lia)) as [E1 E2].
    replace (base - bytes_in_word * n2w (i + 1))%w
      with (base - bytes_in_word - bytes_in_word * n2w (i - 1 + 1))%w.
    + split; [|exact E2]. rewrite E1. replace i with (SUC (i - 1)) at 2 by (lia).
      rewrite EL_SUC. reflexivity.
    + replace (i + 1) with ((i - 1 + 1) + 1) by lia. rewrite <- (word_add_n2w (i - 1 + 1) 1). wring.
Qed.

Lemma word_list_rev_write {B} : forall (xs : list B) (base : word a) p m d i v,
  STAR (word_list_rev base xs) p (fun2set (m, d)) -> i < LENGTH xs ->
  STAR (word_list_rev base (LUPDATE v i xs)) p (fun2set ((((base - bytes_in_word * n2w (i + 1))%w) =+ v) m, d)).
Proof.
  induction xs as [|x xs IH]; intros base p m d i v Hs Hi; [cbn in Hi; lia|].
  rewrite LENGTH_cons_N in Hi. cbn [word_list_rev] in Hs. rewrite <- STAR_ASSOC in Hs.
  destruct (N.eq_dec i 0) as [->|Hi0].
  - cbn [LUPDATE N.eqb word_list_rev]. rewrite <- STAR_ASSOC.
    replace (base - bytes_in_word * n2w (0 + 1))%w with (base - bytes_in_word)%w by wring.
    exact (sep_write _ _ _ _ _ _ Hs).
  - replace (LUPDATE v i (x :: xs)) with (x :: LUPDATE v (i - 1) xs)
      by (cbn [LUPDATE]; destruct (N.eqb_spec i 0); [lia|]; f_equal; f_equal; lia).
    cbn [word_list_rev]. rewrite <- STAR_ASSOC, STAR_swap_l. rewrite STAR_swap_l in Hs.
    replace (base - bytes_in_word * n2w (i + 1))%w
      with (base - bytes_in_word - bytes_in_word * n2w (i - 1 + 1))%w.
    + apply IH; [exact Hs|lia].
    + replace (i + 1) with ((i - 1 + 1) + 1) by lia. rewrite <- (word_add_n2w (i - 1 + 1) 1). wring.
Qed.

Lemma map_update_LUPDATE {A B} `{EqDecision A} `{Inhabited A} (g g' : A -> B) x0 name : forall (l : list A) i,
  ALL_DISTINCT l = true -> i < LENGTH l -> EL i l = name ->
  g' name = x0 -> (forall n, n <> name -> g' n = g n) ->
  MAP g' l = LUPDATE x0 i (MAP g l).
Proof.
  induction l as [|y l IH]; intros i Hd Hi Hel Hn Ho; [cbn in Hi; lia|].
  cbn [ALL_DISTINCT] in Hd. apply andb_true_iff in Hd as [Hy Hd]. rewrite LENGTH_cons_N in Hi.
  cbn [map]. destruct (N.eq_dec i 0) as [->|Hi0].
  - cbn [LUPDATE N.eqb]. cbn [EL num_rec HD] in Hel. change (EL 0 (y :: l)) with y in Hel. subst y.
    f_equal; [exact Hn|]. apply map_ext_in. intros z Hz. apply Ho. intros ->.
    apply MEM_In in Hz. apply negb_true_iff in Hy. rewrite Hz in Hy; discriminate.
  - replace (LUPDATE x0 i (g y :: MAP g l)) with (g y :: LUPDATE x0 (i - 1) (MAP g l))
      by (cbn [LUPDATE]; destruct (N.eqb_spec i 0); [lia|]; f_equal; f_equal; lia).
    replace i with (SUC (i - 1)) in Hel by (lia). rewrite EL_SUC in Hel. cbn [TL] in Hel.
    f_equal.
    + apply Ho. intros ->. apply negb_true_iff in Hy.
      assert (Hin : In (EL (i - 1) l) l) by (rewrite EL_nth by lia; apply nth_In; rewrite LENGTH_length in Hi; lia).
      rewrite Hel in Hin. apply MEM_In in Hin. rewrite Hin in Hy; discriminate.
    + apply IH; auto. lia.
Qed.

End StoreHelpers.

Section Batch6.
Context {a : N} {cfg ffi_t : Type}.
Local Open Scope word_scope.

Lemma sr_mem_S (X S L : (word a * word_loc a -> Prop) -> Prop) : STAR (STAR X S) L = STAR S (STAR X L).
Proof. rewrite <- STAR_ASSOC, STAR_swap_l. reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "mem_load_lemma" *)
Local Theorem mem_load_lemma : forall name (s : state a cfg ffi_t) x (c : word a) (t1 : state a cfg ffi_t),
  MEM name stack_remove.store_list /\
  FLOOKUP (store s) name = SOME x /\
  STAR (STAR (STAR (STAR (memory (stackSem.memory s) (mdomain s))
        (word_list (the_SOME_Word (FLOOKUP (store s) BitmapBase) << word_shift a)
           (MAP Word (bitmaps s) ++ MAP Word (wordSem.buffer_buffer (data_buffer s)))))
        (word_list_exists ((the_SOME_Word (FLOOKUP (store s) BitmapBase) << word_shift a) +
             bytes_in_word * n2w (LENGTH (wordSem.buffer_buffer (data_buffer s)) + LENGTH (bitmaps s)))
           (wordSem.space_left (data_buffer s))))
        (word_store c (store s)))
      (word_list c (stack s))
      (fun2set (stackSem.memory t1, mdomain t1)) ->
  mem_load (c + stack_remove.store_offset name) t1 = SOME x.
Proof.
  intros name s x c t1 (Hm & Hx & Hs). rewrite sr_mem_S in Hs. unfold word_store in Hs.
  destruct (store_pos_MEM name Hm) as (i & Ep & Hi & Hel).
  rewrite (store_offset_pos name i Ep).
  assert (Hi' : (i < LENGTH (MAP (fun name => match FLOOKUP (store s) name with NONE => Word (n2w 0) | SOME x => x end)
                                  stack_remove.store_list))%N)
    by (rewrite LENGTH_length, length_map, <- LENGTH_length; exact Hi).
  destruct (word_list_rev_read _ _ _ _ _ i Hs Hi') as [E1 E2].
  rewrite EL_map_N in E1 by exact Hi. rewrite Hel, Hx in E1.
  replace (c + - (bytes_in_word * n2w (i + 1)%N)) with (c - bytes_in_word * n2w (i + 1)%N) by wring.
  unfold mem_load. destruct (classical_dec _); [rewrite E1; reflexivity|contradiction].
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "mem_load_lemma2" *)
Local Theorem mem_load_lemma2 : forall {source_cfg source_ffi : Type} name (s : state a source_cfg source_ffi) (c : word a) (t1 : state a cfg ffi_t),
  MEM name stack_remove.store_list /\
  STAR (STAR (STAR (STAR (memory (stackSem.memory s) (mdomain s))
        (word_list (the_SOME_Word (FLOOKUP (store s) BitmapBase) << word_shift a)
           (MAP Word (bitmaps s) ++ MAP Word (wordSem.buffer_buffer (data_buffer s)))))
        (word_list_exists ((the_SOME_Word (FLOOKUP (store s) BitmapBase) << word_shift a) +
             bytes_in_word * n2w (LENGTH (wordSem.buffer_buffer (data_buffer s)) + LENGTH (bitmaps s)))
           (wordSem.space_left (data_buffer s))))
        (word_store c (store s)))
      (word_list c (stack s))
      (fun2set (stackSem.memory t1, mdomain t1)) ->
  c + stack_remove.store_offset name IN mdomain t1.
Proof.
  intros source_cfg source_ffi name s c t1 (Hm & Hs). rewrite sr_mem_S in Hs. unfold word_store in Hs.
  destruct (store_pos_MEM name Hm) as (i & Ep & Hi & Hel).
  rewrite (store_offset_pos name i Ep).
  assert (Hi' : (i < LENGTH (MAP (fun name => match FLOOKUP (store s) name with NONE => Word (n2w 0) | SOME x => x end)
                                  stack_remove.store_list))%N)
    by (rewrite LENGTH_length, length_map, <- LENGTH_length; exact Hi).
  destruct (word_list_rev_read _ _ _ _ _ i Hs Hi') as [_ E2].
  replace (c + - (bytes_in_word * n2w (i + 1)%N)) with (c - bytes_in_word * n2w (i + 1)%N) by wring.
  exact E2.
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "assoc_lem" *)
Local Theorem assoc_lem : forall {T} (A B C : (T -> Prop) -> Prop), STAR (STAR A B) C = STAR (STAR B C) A.
Proof. intros T A B C. rewrite <- STAR_ASSOC, STAR_COMM. reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "store_write_lemma" *)
Local Theorem store_write_lemma : forall name (s : state a cfg ffi_t) (c : word a) m d x,
  MEM name stack_remove.store_list /\
  STAR (STAR (STAR (STAR (memory (stackSem.memory s) (mdomain s))
        (word_list (the_SOME_Word (FLOOKUP (store s) BitmapBase) << word_shift a)
           (MAP Word (bitmaps s) ++ MAP Word (wordSem.buffer_buffer (data_buffer s)))))
        (word_list_exists ((the_SOME_Word (FLOOKUP (store s) BitmapBase) << word_shift a) +
             bytes_in_word * n2w (LENGTH (wordSem.buffer_buffer (data_buffer s)) + LENGTH (bitmaps s)))
           (wordSem.space_left (data_buffer s))))
        (word_store c (store s)))
      (word_list c (stack s))
      (fun2set (m, d)) ->
  STAR (STAR (STAR (STAR (memory (stackSem.memory s) (mdomain s))
        (word_list (the_SOME_Word (FLOOKUP (store s) BitmapBase) << word_shift a)
           (MAP Word (bitmaps s) ++ MAP Word (wordSem.buffer_buffer (data_buffer s)))))
        (word_list_exists ((the_SOME_Word (FLOOKUP (store s) BitmapBase) << word_shift a) +
             bytes_in_word * n2w (LENGTH (wordSem.buffer_buffer (data_buffer s)) + LENGTH (bitmaps s)))
           (wordSem.space_left (data_buffer s))))
        (word_store c (store s |+ (name, x))))
      (word_list c (stack s))
      (fun2set ((c + stack_remove.store_offset name =+ x) m, d)).
Proof.
  intros name s c m d x (Hm & Hs). rewrite sr_mem_S in Hs |- *. unfold word_store in Hs |- *.
  destruct (store_pos_MEM name Hm) as (i & Ep & Hi & Hel).
  rewrite (store_offset_pos name i Ep).
  replace (c + - (bytes_in_word * n2w (i + 1)%N)) with (c - bytes_in_word * n2w (i + 1)%N) by wring.
  erewrite (map_update_LUPDATE _ _ x name); [|exact store_list_distinct|exact Hi|exact Hel| |].
  - apply word_list_rev_write; [exact Hs|]. rewrite LENGTH_length, length_map, <- LENGTH_length; exact Hi.
  - cbv beta. rewrite FLOOKUP_UPDATE. destruct (decide (name = name)); [reflexivity|congruence].
  - intros n Hn. cbv beta. rewrite FLOOKUP_UPDATE. destruct (decide (name = n)); [congruence|reflexivity].
Qed.

(*! HOL "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "memory_fun2set_SUBSET" *)
Theorem memory_fun2set_SUBSET : forall {K V : Type} (m1 : K -> V) d1 rest m2 d2,
  STAR (memory m1 d1) rest (fun2set (m2, d2)) -> d1 SUBSET d2.
Proof.
  intros K V m1 d1 rest m2 d2 H b Hb.
  exact (proj1 (memory_fun2set_IMP_read _ _ _ _ _ _ (conj H Hb))).
Qed.

End Batch6.


Section LoopHelpers.
Context {a : N} {cfg ffi_t : Type}.
Implicit Types X Y : state a cfg ffi_t.

Lemma ev_loop (c1 : prog a) X :
  evaluate (Loop c1, X) =
  let '(res, s1) := evaluate (c1, X) in
  if cont_loop res then
    (if (clock s1 =? 0) then (SOME TimeOut, empty_env s1) else evaluate (STOP (Loop c1), dec_clock s1))
  else (exit_loop res, s1).
Proof. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate; reflexivity. Qed.

Lemma ev_break n X : evaluate (stackLang.Break n, X) = (SOME (Break n), X).
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma inst_load0 r ad (b : word a) v X :
  FLOOKUP (regs X) ad = SOME (Word b) -> mem_load b X = SOME v ->
  inst (Mem Load r (Addr ad (n2w 0))) X = SOME (set_var r v X).
Proof. intros H Hm. apply inst_load with b; [exact H|]. rewrite (proj1 WORD_ADD_0). exact Hm. Qed.

Lemma inst_store0 r ad (b : word a) v X :
  FLOOKUP (regs X) ad = SOME (Word b) -> FLOOKUP (regs X) r = SOME v -> b IN mdomain X ->
  inst (Mem Store r (Addr ad (n2w 0))) X = SOME (set_memory ((b =+ v) (stackSem.memory X)) X).
Proof.
  intros H Hr Hd. rewrite (inst_store r ad (n2w 0) b v X H Hr); rewrite (proj1 WORD_ADD_0); [reflexivity|exact Hd].
Qed.

Lemma bit0_test (w : word a) : fcp_index w 0 = negb (bool_decide ((w && n2w 1)%w = n2w 0)).
Proof.
  pose proof (word_bit_test 0 w) as H. rewrite word_bit_index in H. cbn [N.pow] in H.
  replace (0 <? dimindex a) with true in H by (symmetry; apply N.ltb_lt; pose proof (DIMINDEX_GT_0 a); lia).
  cbn [andb] in H. unfold is_true in H.
  destruct (bool_decide ((w && n2w 1)%w = n2w 0)) eqn:E; cbn [negb].
  - apply bool_decide_spec in E. destruct (fcp_index w 0); [|reflexivity]. exfalso; apply (proj1 H eq_refl), E.
  - apply bool_decide_false in E. apply H, E.
Qed.

Lemma word_sh_lsr1 (w : word a) : good_dimindex a -> wordLang.word_sh ast.Lsr w (w2n (n2w 1 : word a)) = Some (w >>> 1)%w.
Proof.
  intros Hg. rewrite word_1_n2w. unfold wordLang.word_sh.
  replace (dimindex a <=? 1) with false by (symmetry; apply N.leb_gt; destruct Hg as [E|E]; rewrite E; lia).
  reflexivity.
Qed.

Lemma word_list_read {B} `{Inhabited B} : forall (xs : list B) (base : word a) p m d i,
  STAR (word_list base xs) p (fun2set (m, d)) -> i < LENGTH xs ->
  m (base + bytes_in_word * n2w i)%w = EL i xs /\ (base + bytes_in_word * n2w i)%w IN d.
Proof.
  induction xs as [|x xs IH]; intros base p m d i Hs Hi; [cbn in Hi; lia|].
  rewrite LENGTH_cons_N in Hi. cbn [word_list] in Hs. rewrite <- STAR_ASSOC in Hs.
  destruct (N.eq_dec i 0) as [->|Hi0].
  - replace (base + bytes_in_word * n2w 0)%w with base by wring.
    exact (sep_read _ _ _ _ _ Hs).
  - rewrite STAR_swap_l in Hs. destruct (IH _ _ _ _ (i - 1) Hs ltac:(lia)) as [E1 E2].
    replace (base + bytes_in_word * n2w i)%w with (base + bytes_in_word + bytes_in_word * n2w (i - 1))%w.
    + split; [|exact E2]. rewrite E1. replace i with (SUC (i - 1)) at 2 by lia.
      rewrite EL_SUC. reflexivity.
    + replace i with (i - 1 + 1) at 2 by lia. rewrite <- (word_add_n2w (i - 1) 1). wring.
Qed.

Lemma state_ext_fw X Y :
  regs X = regs Y -> fp_regs X = fp_regs Y -> store X = store Y -> stack X = stack Y ->
  stack_space X = stack_space Y -> stackSem.memory X = stackSem.memory Y -> mdomain X = mdomain Y ->
  sh_mdomain X = sh_mdomain Y -> bitmaps X = bitmaps Y -> stackSem.compile X = stackSem.compile Y ->
  compile_oracle X = compile_oracle Y -> code_buffer X = code_buffer Y -> data_buffer X = data_buffer Y ->
  gc_fun X = gc_fun Y -> use_stack X = use_stack Y -> use_store X = use_store Y ->
  use_alloc X = use_alloc Y -> clock X = clock Y -> code X = code Y -> ffi X = ffi Y ->
  ffi_save_regs X = ffi_save_regs Y -> be X = be Y -> X = Y.
Proof. destruct X, Y; cbn; intros; subst; reflexivity. Qed.

Lemma set_regs_memory_same X : set_regs (regs X) (set_memory (stackSem.memory X) X) = X.
Proof. destruct X; reflexivity. Qed.

End LoopHelpers.

Ltac fmap_solve :=
  apply fmap_ext; let key := fresh "key" in intros key; rewrite ?FLOOKUP_UPDATE;
  repeat match goal with |- context [decide (?x = ?y)] => destruct (decide (x = y)); subst end;
  try congruence; try reflexivity; try lia.

Section CompCorrectDefs.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.

(** Galette-only: the conclusion of [comp_correct] for one program. *)
Definition cc_post jump off k (r : option (result a)) (s2 t2 : state a c ffi_t) : Prop :=
  match r with
  | SOME (Halt _) => ffi t2 = ffi s2
  | SOME TimeOut => ffi t2 = ffi s2
  | SOME (FinalFFI _) => ffi t2 = ffi s2
  | _ => state_rel jump off k s2 t2
  end.

Definition cc_concl jump off k (p : prog a) (r : option (result a)) (s2 t1 : state a c ffi_t) : Prop :=
  exists ck, (jump = false -> ck = 0) /\ exists t2, evaluate (stack_remove.comp jump off k p, set_clock (ck + clock t1) t1) = (r, t2) /\
                cc_post jump off k r s2 t2.

Lemma cc_zero jump off k p r s2 t1 t2 :
  evaluate (stack_remove.comp jump off k p, t1) = (r, t2) -> cc_post jump off k r s2 t2 ->
  cc_concl jump off k p r s2 t1.
Proof. intros E P. exists 0; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. rewrite N.add_0_l, set_clock_same. split; assumption. Qed.

(** State-relation accessors. *)
Lemma sr_use_store jump off k s t : state_rel jump off k s t -> use_store s = true.
Proof. intros H; unfold state_rel in H; destruct_ands; assumption. Qed.
Lemma sr_use_stack_t jump off k s t : state_rel jump off k s t -> use_stack t = false.
Proof. intros H; unfold state_rel in H; destruct_ands; apply not_true_is_false; assumption. Qed.
Lemma sr_use_store_t jump off k s t : state_rel jump off k s t -> use_store t = false.
Proof. intros H; unfold state_rel in H; destruct_ands; apply not_true_is_false; assumption. Qed.
Lemma sr_use_alloc_s jump off k s t : state_rel jump off k s t -> use_alloc s = false.
Proof. intros H; unfold state_rel in H; destruct_ands; apply not_true_is_false; assumption. Qed.
Lemma sr_use_alloc_t jump off k s t : state_rel jump off k s t -> use_alloc t = false.
Proof. intros H; unfold state_rel in H; destruct_ands; apply not_true_is_false; assumption. Qed.
Lemma sr_code_buffer jump off k s t : state_rel jump off k s t -> code_buffer t = code_buffer s.
Proof. intros H; unfold state_rel in H; destruct_ands; assumption. Qed.
Lemma sr_sh_mdomain jump off k s t : state_rel jump off k s t -> sh_mdomain t = sh_mdomain s.
Proof. intros H; unfold state_rel in H; destruct_ands; assumption. Qed.
Lemma sr_ffi_save_regs jump off k s t : state_rel jump off k s t -> ffi_save_regs t = ffi_save_regs s.
Proof. intros H; unfold state_rel in H; destruct_ands; assumption. Qed.
Lemma sr_k2 jump off k s t : state_rel jump off k s t -> FLOOKUP (regs t) (k + 2) = FLOOKUP (store s) CurrHeap.
Proof. intros H; unfold state_rel in H; destruct_ands; assumption. Qed.
Lemma sr_code_rel jump off k s t : state_rel jump off k s t -> code_rel jump off k (code s) (code t).
Proof. intros H; unfold state_rel in H; destruct_ands; assumption. Qed.

Lemma state_rel_empty_env_ffi jump off k s t :
  state_rel jump off k s t -> ffi (empty_env t) = ffi (empty_env s).
Proof. intros H; exact (sr_ffi _ _ _ _ _ H). Qed.

Lemma state_rel_set_code_buffer jump off k s t cb :
  state_rel jump off k s t -> state_rel jump off k (set_code_buffer cb s) (set_code_buffer cb t).
Proof. intros H. unfold state_rel in *; cbv zeta in *; stk_fields. destruct_ands. tauto. Qed.

Lemma state_rel_set_ffi jump off k s t f :
  state_rel jump off k s t -> state_rel jump off k (set_ffi f s) (set_ffi f t).
Proof. intros H. unfold state_rel in *; cbv zeta in *; stk_fields. destruct_ands. tauto. Qed.

Lemma state_rel_dec_clock jump off k s t :
  state_rel jump off k s t -> state_rel jump off k (dec_clock s) (dec_clock t).
Proof. exact (state_rel_IMP jump off k s t). Qed.

End CompCorrectDefs.

Ltac sr_bool :=
  repeat match goal with
  | Hx : (_ && _)%bool = true |- _ => apply andb_true_iff in Hx as [? ?]
  | Hx : is_true (_ && _)%bool |- _ => apply andb_true_iff in Hx as [? ?]
  | Hx : (_ <? _)%N = true |- _ => apply N.ltb_lt in Hx
  | Hx : is_true (_ <? _)%N |- _ => apply N.ltb_lt in Hx
  | Hx : negb _ = true |- _ => apply negb_true_iff in Hx
  | Hx : is_true (negb _) |- _ => apply negb_true_iff in Hx
  | Hx : bool_decide _ = false |- _ => apply bool_decide_false in Hx
  end.

Section SimpleCases.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Variables (jump : bool) (off : word a * word a) (k : N).

Lemma cc_skip s1 r s2 t1 :
  evaluate (Skip, s1) = (r, s2) -> state_rel jump off k s1 t1 -> cc_concl jump off k Skip r s2 t1.
Proof.
  intros He H. rewrite ev_skip in He. injection He as <- <-.
  apply (cc_zero _ _ _ _ _ _ _ t1); [apply ev_skip|exact H].
Qed.

Lemma cc_halt v s1 r s2 t1 :
  evaluate (stackLang.Halt v, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (stackLang.Halt v : prog a) k = true -> cc_concl jump off k (stackLang.Halt v) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb; sr_bool.
  rewrite ev_halt in He. rewrite <- (sr_get_var _ _ _ _ _ _ H Hb) in He.
  destruct (get_var v t1) as [w|] eqn:Ew; injection He as <- <-; [|congruence].
  apply (cc_zero _ _ _ _ _ _ _ (empty_env t1)); [cbn [stack_remove.comp]; rewrite ev_halt, Ew; reflexivity|].
  exact (sr_ffi _ _ _ _ _ H).
Qed.

Lemma ev_alloc_eq n (X : state a c ffi_t) :
  evaluate (Alloc n, X) =
  if negb (use_alloc X) then (SOME Error, X) else
  match get_var n X with SOME (Word w) => alloc w X | _ => (SOME Error, X) end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_alloc n s1 r s2 t1 :
  evaluate (Alloc n, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  cc_concl jump off k (Alloc n) r s2 t1.
Proof.
  intros He Hr H. rewrite ev_alloc_eq, (sr_use_alloc_s _ _ _ _ _ H) in He. injection He as <- _. congruence.
Qed.

Lemma cc_inst i s1 r s2 t1 :
  evaluate (Inst i, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (Inst i) k = true -> cc_concl jump off k (Inst i) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb. rewrite ev_inst in He.
  destruct (inst i s1) as [s'|] eqn:Ei; injection He as <- <-; [|congruence].
  destruct (state_rel_inst jump off k s1 t1 i s' (conj H (conj Hb Ei))) as (t' & Et & R).
  apply (cc_zero _ _ _ _ _ _ _ t'); [cbn [stack_remove.comp]; rewrite ev_inst, Et; reflexivity|exact R].
Qed.

Lemma ev_get_eq v name (X : state a c ffi_t) :
  evaluate (Get v name, X) =
  if negb (use_store X) then (SOME Error, X) else
  match FLOOKUP (store X) name with SOME x => (NONE, set_var v x X) | NONE => (SOME Error, X) end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_get v name s1 r s2 t1 :
  evaluate (Get v name, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (Get v name : prog a) k = true -> cc_concl jump off k (Get v name) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb; sr_bool.
  rewrite ev_get_eq, (sr_use_store _ _ _ _ _ H) in He. cbn [negb] in He.
  destruct (FLOOKUP (store s1) name) as [x|] eqn:Ex; injection He as <- <-; [|congruence].
  apply (cc_zero _ _ _ _ _ _ _ (set_var v x t1)); [|apply state_rel_set_var; split; [exact H|exact Hb]].
  cbn [stack_remove.comp]. destruct (decide (name = CurrHeap)) as [->|Hn].
  - apply ev_inst_some, inst_move. rewrite (sr_k2 _ _ _ _ _ H). exact Ex.
  - destruct (state_rel_get_var_k _ _ _ _ _ H) as (c0 & Hk1 & _ & _ & _ & Hm).
    destruct (decide (name = CurrHeap)) as [|_]; [contradiction|].
    apply ev_inst_some. apply (inst_load v (k + 1) (stack_remove.store_offset name) c0); [exact Hk1|].
    exact (mem_load_lemma name s1 x c0 t1 (conj (name_cases name Hn) (conj Ex Hm))).
Qed.

End SimpleCases.

Section SimpleCases2.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Variables (jump : bool) (off : word a * word a) (k : N).

Lemma sr_mem_form (M : (word a * word_loc a -> Prop) -> Prop) (bp : word a) (bms buf : list (word a)) sl S L :
  STAR (STAR (STAR (STAR M (word_list bp (MAP Word (bms ++ buf))))
      (word_list_exists (bp + bytes_in_word * n2w (LENGTH (bms ++ buf)))%w sl)) S) L =
  STAR (STAR (STAR (STAR M (word_list bp (MAP Word bms ++ MAP Word buf)))
      (word_list_exists (bp + bytes_in_word * n2w (LENGTH buf + LENGTH bms))%w sl)) S) L.
Proof. rewrite map_app, LENGTH_app_N, (N.add_comm (LENGTH bms)). reflexivity. Qed.

Lemma state_rel_set_CurrHeap s t w :
  state_rel jump off k s t -> state_rel jump off k (set_store CurrHeap w s) (set_var (k + 2) w t).
Proof.
  intros H. unfold state_rel, set_store, set_var in *; cbv zeta in *; stk_fields.
  rewrite !(FLOOKUP_UPDATE (regs t)), !(FLOOKUP_UPDATE (store s)).
  destruct (decide (k + 2 = k + 2)) as [_|]; [|congruence].
  destruct (decide (k + 2 = k + 1)) as [|_]; [lia|].
  destruct (decide (k + 2 = k)) as [|_]; [lia|].
  destruct (decide (CurrHeap = CurrHeap)) as [_|]; [|congruence].
  destruct (decide (CurrHeap = BitmapBase)) as [|_]; [discriminate|].
  destruct_ands. repeat (split; [assumption|]).
  split; [intros n Hn; rewrite FLOOKUP_UPDATE; destruct (decide (k + 2 = n)); [lia|auto]|].
  repeat (split; [try assumption; try reflexivity|]).
  destruct (FLOOKUP (regs t) (k + 1)) as [[base|]|]; try contradiction.
  destruct_ands. repeat (split; [assumption|]). rewrite !word_store_CurrHeap. assumption.
Qed.

Lemma ev_set_eq name v (X : state a c ffi_t) :
  evaluate (Set_ name v, X) =
  if negb (use_store X) then (SOME Error, X) else
  match get_var v X with SOME w => (NONE, set_store name w X) | NONE => (SOME Error, X) end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_set name v s1 r s2 t1 :
  evaluate (Set_ name v, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (Set_ name v : prog a) k = true -> cc_concl jump off k (Set_ name v) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hb Hbm].
  apply N.ltb_lt in Hb. apply negb_true_iff, bool_decide_false in Hbm.
  rewrite ev_set_eq, (sr_use_store _ _ _ _ _ H) in He. cbn [negb] in He.
  destruct (get_var v s1) as [w|] eqn:Ew; injection He as <- <-; [|congruence].
  cbn [stack_remove.comp]. destruct (decide (name = CurrHeap)) as [->|Hn].
  - apply (cc_zero _ _ _ _ _ _ _ (set_var (k + 2) w t1)); [|apply state_rel_set_CurrHeap; exact H].
    apply ev_inst_some, inst_move. rewrite <- (sr_get_var _ _ _ _ _ _ H Hb) in Ew. exact Ew.
  - pose proof (name_cases name Hn) as Hmem.
    destruct (state_rel_get_var_k _ _ _ _ _ H) as (c0 & Hk1 & _ & _ & _ & Hm).
    pose proof (mem_load_lemma2 name s1 c0 t1 (conj Hmem Hm)) as Hd.
    set (ad := (c0 + stack_remove.store_offset name)%w) in *.
    apply (cc_zero _ _ _ _ _ _ _ (set_memory ((ad =+ w) (stackSem.memory t1)) t1)).
    + cbn [stack_remove.comp]. destruct (decide (name = CurrHeap)) as [|_]; [contradiction|].
      apply ev_inst_some. apply inst_store; [exact Hk1| |exact Hd].
      rewrite <- (sr_get_var _ _ _ _ _ _ H Hb) in Ew. exact Ew.
    + cbn [cc_post]. unfold state_rel, set_store in *; cbv zeta in *; stk_fields.
      rewrite !(FLOOKUP_UPDATE (store s1)).
      destruct (decide (name = CurrHeap)) as [|_]; [contradiction|].
      destruct (decide (name = BitmapBase)) as [|_]; [contradiction|].
      destruct_ands. repeat (split; [assumption|]).
      destruct (FLOOKUP (regs t1) (k + 1)) as [[base|]|] eqn:Eb; try contradiction.
      unfold get_var in Hk1. rewrite Eb in Hk1. injection Hk1 as <-.
      destruct_ands. repeat (split; [assumption|]).
      rewrite sr_mem_form in *. subst ad.
      apply (store_write_lemma name s1 base). split; [exact Hmem|assumption].
Qed.

Lemma ev_opcurrheap_eq op v src (X : state a c ffi_t) :
  evaluate (OpCurrHeap op v src, X) =
  if negb (use_store X) then (SOME Error, X) else
  match word_exp X (wordLang.Op op [wordLang.Var src; wordLang.Lookup CurrHeap]) with
  | SOME w => (NONE, set_var v (Word w) X)
  | _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_opcurrheap op v src s1 r s2 t1 :
  evaluate (OpCurrHeap op v src, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (OpCurrHeap op v src : prog a) k = true -> cc_concl jump off k (OpCurrHeap op v src) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb; sr_bool.
  rewrite ev_opcurrheap_eq, (sr_use_store _ _ _ _ _ H) in He. cbn [negb] in He.
  destruct (word_exp s1 (wordLang.Op op [wordLang.Var src; wordLang.Lookup CurrHeap])) as [w|] eqn:Ew;
    injection He as <- <-; [|congruence].
  apply (cc_zero _ _ _ _ _ _ _ (set_var v (Word w) t1)); [|apply state_rel_set_var; split; [exact H|exact H0]].
  cbn [stack_remove.comp]. apply ev_inst_some. cbn [inst].
  assert (Hne : bool_decide (@Reg a (k + 2) = Reg src) = false)
    by (apply bd_false; intros E; injection E as E; lia).
  rewrite Hne, Bool.andb_false_r. unfold assign.
  replace (word_exp t1 (wordLang.Op op [wordLang.Var src; wordLang.Var (k + 2)])) with (SOME w); [reflexivity|].
  rewrite <- Ew. cbn [word_exp MAP]. rewrite (state_rel_regs _ _ _ _ _ _ H H1), (sr_k2 _ _ _ _ _ H). reflexivity.
Qed.

Lemma ev_tick_eq (X : state a c ffi_t) :
  evaluate (Tick, X) = if (clock X =? 0) then (SOME TimeOut, empty_env X) else (NONE, dec_clock X).
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_tick s1 r s2 t1 :
  evaluate (Tick, s1) = (r, s2) -> state_rel jump off k s1 t1 -> cc_concl jump off k Tick r s2 t1.
Proof.
  intros He H. rewrite ev_tick_eq in He. pose proof (sr_clock _ _ _ _ _ H) as Hc.
  destruct (clock s1 =? 0) eqn:Ec; injection He as <- <-.
  - apply (cc_zero _ _ _ _ _ _ _ (empty_env t1)); [cbn [stack_remove.comp]; rewrite ev_tick_eq, Hc, Ec; reflexivity|].
    exact (sr_ffi _ _ _ _ _ H).
  - apply (cc_zero _ _ _ _ _ _ _ (dec_clock t1)); [cbn [stack_remove.comp]; rewrite ev_tick_eq, Hc, Ec; reflexivity|].
    apply state_rel_dec_clock, H.
Qed.

Lemma ev_return_eq n (X : state a c ffi_t) :
  evaluate (Return n, X) =
  match get_var n X with SOME (Loc l1 l2) => (SOME (Result (Loc l1 l2)), X) | _ => (SOME Error, X) end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma ev_raise_eq n (X : state a c ffi_t) :
  evaluate (Raise n, X) =
  match get_var n X with SOME (Loc l1 l2) => (SOME (Exception (Loc l1 l2)), X) | _ => (SOME Error, X) end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_return n s1 r s2 t1 :
  evaluate (Return n, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (Return n : prog a) k = true -> cc_concl jump off k (Return n) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb; sr_bool.
  rewrite ev_return_eq, <- (sr_get_var _ _ _ _ _ _ H Hb) in He.
  destruct (get_var n t1) as [[|l1 l2]|] eqn:Eg; injection He as <- <-; try congruence.
  apply (cc_zero _ _ _ _ _ _ _ t1); [cbn [stack_remove.comp]; rewrite ev_return_eq, Eg; reflexivity|exact H].
Qed.

Lemma cc_raise n s1 r s2 t1 :
  evaluate (Raise n, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (Raise n : prog a) k = true -> cc_concl jump off k (Raise n) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb; sr_bool.
  rewrite ev_raise_eq, <- (sr_get_var _ _ _ _ _ _ H Hb) in He.
  destruct (get_var n t1) as [[|l1 l2]|] eqn:Eg; injection He as <- <-; try congruence.
  apply (cc_zero _ _ _ _ _ _ _ t1); [cbn [stack_remove.comp]; rewrite ev_raise_eq, Eg; reflexivity|exact H].
Qed.

Lemma cc_break n s1 r s2 t1 :
  evaluate (stackLang.Break n, s1) = (r, s2) -> state_rel jump off k s1 t1 ->
  cc_concl jump off k (stackLang.Break n) r s2 t1.
Proof.
  intros He H. rewrite ev_break in He. injection He as <- <-.
  apply (cc_zero _ _ _ _ _ _ _ t1); [apply ev_break|exact H].
Qed.

Lemma ev_continue n (X : state a c ffi_t) : evaluate (stackLang.Continue n, X) = (SOME (Continue n), X).
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_continue n s1 r s2 t1 :
  evaluate (stackLang.Continue n, s1) = (r, s2) -> state_rel jump off k s1 t1 ->
  cc_concl jump off k (stackLang.Continue n) r s2 t1.
Proof.
  intros He H. rewrite ev_continue in He. injection He as <- <-.
  apply (cc_zero _ _ _ _ _ _ _ t1); [apply ev_continue|exact H].
Qed.

Lemma ev_cbw_eq r1 r2 (X : state a c ffi_t) :
  evaluate (CodeBufferWrite r1 r2, X) =
  match get_var r1 X, get_var r2 X with
  | SOME (Word w1), SOME (Word w2) =>
      match wordSem.buffer_write (code_buffer X) w1 (w2w w2) with
      | SOME new_cb => (NONE, set_code_buffer new_cb X)
      | _ => (SOME Error, X)
      end
  | _, _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_cbw r1 r2 s1 r s2 t1 :
  evaluate (CodeBufferWrite r1 r2, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (CodeBufferWrite r1 r2 : prog a) k = true -> cc_concl jump off k (CodeBufferWrite r1 r2) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb; sr_bool.
  rewrite ev_cbw_eq, <- (sr_get_var _ _ _ _ _ _ H H0), <- (sr_get_var _ _ _ _ _ _ H H1),
    <- (sr_code_buffer _ _ _ _ _ H) in He.
  destruct (get_var r1 t1) as [[w1|]|] eqn:E1; try (injection He as <- <-; congruence).
  destruct (get_var r2 t1) as [[w2|]|] eqn:E2; try (injection He as <- <-; congruence).
  destruct (wordSem.buffer_write (code_buffer t1) w1 (w2w w2)) as [cb|] eqn:Eb; injection He as <- <-; [|congruence].
  apply (cc_zero _ _ _ _ _ _ _ (set_code_buffer cb t1)).
  - cbn [stack_remove.comp]. rewrite ev_cbw_eq, E1, E2, Eb. reflexivity.
  - rewrite (sr_code_buffer _ _ _ _ _ H) in Eb. cbn [cc_post].
    replace (set_code_buffer cb s1) with (set_code_buffer cb s1) by reflexivity.
    apply state_rel_set_code_buffer, H.
Qed.

Lemma ev_locvalue_eq r l1 l2 (X : state a c ffi_t) :
  evaluate (LocValue r l1 l2, X) =
  if classical_dec (loc_check (code X) (l1, l2)) then (NONE, set_var r (Loc l1 l2) X) else (SOME Error, X).
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_locvalue rg l1 l2 s1 r s2 t1 :
  evaluate (LocValue rg l1 l2, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (LocValue rg l1 l2 : prog a) k = true -> cc_concl jump off k (LocValue rg l1 l2) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb; sr_bool.
  rewrite ev_locvalue_eq in He. destruct (classical_dec _) as [Hl|]; injection He as <- <-; [|congruence].
  pose proof (code_rel_loc_check _ _ _ _ _ _ _ (conj (sr_code_rel _ _ _ _ _ H) Hl)) as Hl'.
  apply (cc_zero _ _ _ _ _ _ _ (set_var rg (Loc l1 l2) t1)).
  - cbn [stack_remove.comp]. rewrite ev_locvalue_eq. destruct (classical_dec _); [reflexivity|contradiction].
  - apply state_rel_set_var; split; [exact H|exact Hb].
Qed.

Lemma cc_stackalloc n s1 r s2 t1 :
  evaluate (StackAlloc n, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  cc_concl jump off k (StackAlloc n) r s2 t1.
Proof.
  intros He Hr H.
  destruct (evaluate_stack_alloc off jump k n r s1 s2 t1 (conj He (conj Hr H))) as (ck & Tax & t2 & E & P).
  exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split; [exact E|].
  rewrite ev_stackalloc_eq, (sr_use_stack _ _ _ _ _ H) in He. cbn [negb] in He.
  destruct (stack_space s1 <? n); injection He as <- <-.
  - destruct (classical_dec _) as [Hw|_]; [exfalso; exact (Hw _ eq_refl)|exact P].
  - destruct (classical_dec _) as [_|Hn]; [exact P|exfalso; apply Hn; intros w; discriminate].
Qed.

Lemma cc_stackfree n s1 r s2 t1 :
  evaluate (StackFree n, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  cc_concl jump off k (StackFree n) r s2 t1.
Proof.
  intros He Hr H.
  destruct (evaluate_stack_free jump off k n r s1 s2 t1 (conj He (conj Hr H))) as (ck & Tax & t2 & E & P).
  exists ck; split; [intros Jflag; try specialize (Tax Jflag);try specialize (Tax2 Jflag);lia|]; exists t2. split; [exact E|].
  rewrite ev_stackfree_eq, (sr_use_stack _ _ _ _ _ H) in He. cbn [negb] in He.
  destruct (LENGTH (stack s1) <? stack_space s1 + n); injection He as <- <-; [congruence|exact P].
Qed.

End SimpleCases2.


(** Galette-only: AC reasoning on separating conjunctions. *)
Ltac star_front x :=
  repeat first [ rewrite (STAR_swap_l _ x _) | rewrite (STAR_COMM _ x) ].

Ltac star_ac_loop :=
  lazymatch goal with
  | |- ?x = ?x => reflexivity
  | |- ?R = STAR ?x ?r1 => star_front x; apply (f_equal (STAR x)); star_ac_loop
  end.

Ltac star_ac := repeat rewrite <- STAR_ASSOC; star_ac_loop.

Section StackCases.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Variables (jump : bool) (off : word a * word a) (k : N).

Lemma set_var_twice r v1 v2 (X : state a c ffi_t) : set_var r v2 (set_var r v1 X) = set_var r v2 X.
Proof. unfold set_var; cbn [regs set_regs]. rewrite regs_update_twice. reflexivity. Qed.

Lemma set_regs_upd_twice r v1 v2 (X : state a c ffi_t) :
  set_var r v2 (set_regs (regs X |+ (r, v1)) X) = set_var r v2 X.
Proof. unfold set_var; cbn [regs set_regs]. rewrite regs_update_twice. reflexivity. Qed.

(** Reading the stack through [state_rel]. *)
Lemma sr_stack_read s t idx :
  state_rel jump off k s t -> idx < LENGTH (stack s) ->
  exists base, FLOOKUP (regs t) (k + 1) = SOME (Word base) /\
    FLOOKUP (regs t) k = SOME (Word (base + bytes_in_word * n2w (stack_space s))%w) /\
    stackSem.memory t (base + bytes_in_word * n2w idx)%w = EL idx (stack s) /\
    (base + bytes_in_word * n2w idx)%w IN mdomain t.
Proof.
  intros H Hi. destruct (state_rel_get_var_k _ _ _ _ _ H) as (c0 & Hk1 & _ & _ & Hk & Hm).
  exists c0. split; [exact Hk1|]. split; [exact Hk|].
  rewrite STAR_COMM in Hm. exact (word_list_read _ _ _ _ _ idx Hm Hi).
Qed.

Lemma ev_stackload_eq r n (X : state a c ffi_t) :
  evaluate (StackLoad r n, X) =
  if negb (use_stack X) then (SOME Error, X) else
  if (stack_space X + n <? LENGTH (stack X))%N
  then (NONE, set_var r (EL (stack_space X + n) (stack X)) X)
  else (SOME Error, empty_env X).
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma mem_load_of (X : state a c ffi_t) ad v : stackSem.memory X ad = v -> ad IN mdomain X -> mem_load ad X = SOME v.
Proof. intros E D. unfold mem_load. destruct (classical_dec _); [rewrite E; reflexivity|contradiction]. Qed.

Lemma cc_stackload rg n s1 r s2 t1 :
  evaluate (StackLoad rg n, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (StackLoad rg n : prog a) k = true -> cc_concl jump off k (StackLoad rg n) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb; sr_bool.
  rewrite ev_stackload_eq, (sr_use_stack _ _ _ _ _ H) in He. cbn [negb] in He.
  destruct (stack_space s1 + n <? LENGTH (stack s1)) eqn:El; injection He as <- <-; [|congruence].
  apply N.ltb_lt in El.
  destruct (sr_stack_read _ _ _ H El) as (base & Hk1 & Hk & Hm & Hd).
  apply (cc_zero _ _ _ _ _ _ _ (set_var rg (EL (stack_space s1 + n) (stack s1)) t1));
    [|apply state_rel_set_var; split; [exact H|exact Hb]].
  assert (Ea : ((base + bytes_in_word * n2w (stack_space s1)) + stack_remove.word_offset n)%w =
               (base + bytes_in_word * n2w (stack_space s1 + n))%w)
    by (rewrite word_offset_eq, <- word_add_n2w; wring).
  cbn [stack_remove.comp]. cbv zeta.
  destruct (offset_ok 0 off (stack_remove.word_offset n)).
  - apply ev_inst_some. apply (inst_load _ _ _ _ _ _ Hk). rewrite Ea. apply mem_load_of; assumption.
  - unfold stack_remove.stack_load.
    rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_move rg k _ t1 Hk))).
    set (X1 := set_var rg (Word (base + bytes_in_word * n2w (stack_space s1))%w) t1).
    rewrite (ev_seq_none _ _ _ _ (evaluate_upshift rg n X1 _ (FLOOKUP_set_var_same _ _ _))).
    set (X2 := set_regs (regs X1 |+ (rg, Word (base + bytes_in_word * n2w (stack_space s1) +
                                               stack_remove.word_offset n)%w)) X1).
    assert (F2 : FLOOKUP (regs X2) rg = SOME (Word (base + bytes_in_word * n2w (stack_space s1) +
                                                    stack_remove.word_offset n)%w))
      by (subst X2; cbn [regs set_regs]; rewrite FLOOKUP_UPDATE; destruct (decide (rg = rg)); [reflexivity|congruence]).
    assert (M2 : mem_load (base + bytes_in_word * n2w (stack_space s1) + stack_remove.word_offset n)%w X2 =
                 SOME (EL (stack_space s1 + n) (stack s1)))
      by (rewrite Ea; apply mem_load_of; assumption).
    rewrite (ev_inst_some _ _ _ (inst_load0 rg rg _ _ X2 F2 M2)).
    subst X2 X1. rewrite set_regs_upd_twice, set_var_twice. reflexivity.
Qed.

End StackCases.

Section StackCases2.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Variables (jump : bool) (off : word a * word a) (k : N).

Lemma aligned_addr (w base : word a) ss :
  good_dimindex a -> ((w >>> word_shift a) << word_shift a)%w = w ->
  (w + (base + bytes_in_word * n2w ss))%w = (base + bytes_in_word * n2w (ss + w2n (w >>> word_shift a)%w))%w.
Proof.
  intros Hg Ha. rewrite <- Ha at 1. rewrite (lsl_word_shift _ Hg).
  rewrite <- word_add_n2w, <- (n2w_w2n (w >>> word_shift a)%w) at 1. wring.
Qed.

Lemma ev_stackloadany_eq r rn (X : state a c ffi_t) :
  evaluate (StackLoadAny r rn, X) =
  if negb (use_stack X) then (SOME Error, X) else
  match get_var rn X with
  | SOME (Word w) =>
      let i := (stack_space X + w2n (w >>> word_shift a)%w)%N in
      if andb (i <? LENGTH (stack X))%N (bool_decide ((w >>> word_shift a) << word_shift a = w)%w)
      then (NONE, set_var r (EL i (stack X)) X)
      else (SOME Error, empty_env X)
  | _ => (SOME Error, empty_env X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_stackloadany rg rn s1 r s2 t1 :
  evaluate (StackLoadAny rg rn, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (StackLoadAny rg rn : prog a) k = true -> cc_concl jump off k (StackLoadAny rg rn) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hb1 Hb2].
  apply N.ltb_lt in Hb1, Hb2.
  rewrite ev_stackloadany_eq, (sr_use_stack _ _ _ _ _ H) in He. cbn [negb] in He.
  destruct (get_var rn s1) as [[w|]|] eqn:Ew; try (injection He as <- <-; congruence). cbv zeta in He.
  destruct (stack_space s1 + w2n (w >>> word_shift a)%w <? LENGTH (stack s1)) eqn:El;
    [|injection He as <- <-; congruence].
  destruct (bool_decide ((w >>> word_shift a) << word_shift a = w)%w) eqn:Ea;
    [|injection He as <- <-; congruence].
  cbn [andb] in He. injection He as <- <-. apply N.ltb_lt in El. apply bool_decide_spec in Ea.
  destruct (sr_stack_read jump off k _ _ _ H El) as (base & Hk1 & Hk & Hm & Hd).
  apply (cc_zero _ _ _ _ _ _ _ (set_var rg (EL (stack_space s1 + w2n (w >>> word_shift a)%w) (stack s1)) t1));
    [|apply state_rel_set_var; split; [exact H|exact Hb1]].
  cbn [stack_remove.comp].
  rewrite <- (sr_get_var _ _ _ _ _ _ H Hb2) in Ew. unfold get_var in Ew.
  assert (F1 : FLOOKUP (regs (set_var rg (Word w) t1)) rg = SOME (Word w)) by apply FLOOKUP_set_var_same.
  assert (F2 : FLOOKUP (regs (set_var rg (Word w) t1)) k = SOME (Word (base + bytes_in_word * n2w (stack_space s1))%w))
    by (rewrite FLOOKUP_set_var_other by lia; exact Hk).
  assert (EAB : evaluate (Seq (stackLang.move rg rn) (stackLang.add_inst rg k), t1) =
                (NONE, set_var rg (Word (w + (base + bytes_in_word * n2w (stack_space s1)))%w) (set_var rg (Word w) t1))).
  { rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_move rg rn _ t1 Ew))).
    exact (ev_inst_some _ _ _ (inst_add_reg rg rg k _ _ _ F1 F2)). }
  rewrite (ev_seq_none _ _ _ _ EAB).
  rewrite (aligned_addr _ _ _ (sr_good _ _ _ _ _ H) Ea).
  assert (M3 : mem_load (base + bytes_in_word * n2w (stack_space s1 + w2n (w >>> word_shift a)%w))%w
                 (set_var rg (Word (base + bytes_in_word * n2w (stack_space s1 + w2n (w >>> word_shift a)%w))%w)
                   (set_var rg (Word w) t1)) = SOME (EL (stack_space s1 + w2n (w >>> word_shift a)%w) (stack s1)))
    by (apply mem_load_of; assumption).
  rewrite (ev_inst_some _ _ _ (inst_load0 rg rg _ _ _ (FLOOKUP_set_var_same _ _ _) M3)).
  rewrite !set_var_twice. reflexivity.
Qed.

Lemma ev_stackstore_eq r n (X : state a c ffi_t) :
  evaluate (StackStore r n, X) =
  if negb (use_stack X) then (SOME Error, X) else
  if (LENGTH (stack X) <=? stack_space X + n)%N then (SOME Error, empty_env X) else
  match get_var r X with
  | NONE => (SOME Error, empty_env X)
  | SOME v => (NONE, set_stack (LUPDATE v (stack_space X + n) (stack X)) X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_stackstore rg n s1 r s2 t1 :
  evaluate (StackStore rg n, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (StackStore rg n : prog a) k = true -> cc_concl jump off k (StackStore rg n) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb; sr_bool.
  rewrite ev_stackstore_eq, (sr_use_stack _ _ _ _ _ H) in He. cbn [negb] in He.
  destruct (LENGTH (stack s1) <=? stack_space s1 + n) eqn:El; [injection He as <- <-; congruence|].
  apply N.leb_gt in El.
  destruct (get_var rg s1) as [v|] eqn:Ev; injection He as <- <-; [|congruence].
  destruct (sr_stack_read jump off k _ _ _ H El) as (base & Hk1 & Hk & Hm & Hd).
  rewrite <- (sr_get_var _ _ _ _ _ _ H Hb) in Ev. unfold get_var in Ev.
  set (ad := (base + bytes_in_word * n2w (stack_space s1 + n))%w) in *.
  assert (Ea : ((base + bytes_in_word * n2w (stack_space s1)) + stack_remove.word_offset n)%w = ad)
    by (subst ad; rewrite word_offset_eq, <- word_add_n2w; wring).
  assert (R : state_rel jump off k (set_stack (LUPDATE v (stack_space s1 + n) (stack s1)) s1)
                (set_memory ((ad =+ v) (stackSem.memory t1)) t1)).
  { rewrite N.add_comm.
    apply (state_rel_stack_store jump off k s1 t1 (stack s1) (base + bytes_in_word * n2w (stack_space s1))%w n ad v).
    split; [exact H|]. split; [reflexivity|]. split; [exact Hk|]. split; [lia|].
    rewrite word_offset_eq in Ea. exact Ea. }
  apply (cc_zero _ _ _ _ _ _ _ (set_memory ((ad =+ v) (stackSem.memory t1)) t1)); [|exact R].
  cbn [stack_remove.comp]. cbv zeta.
  destruct (offset_ok 0 off (stack_remove.word_offset n)).
  - apply ev_inst_some. rewrite <- Ea. apply (inst_store _ _ _ _ _ _ Hk Ev). rewrite Ea. exact Hd.
  - unfold stack_remove.stack_store.
    rewrite (ev_seq_none _ _ _ _ (evaluate_upshift k n t1 _ Hk)).
    set (X1 := set_regs (regs t1 |+ (k, Word (base + bytes_in_word * n2w (stack_space s1) + stack_remove.word_offset n)%w)) t1).
    assert (F1 : FLOOKUP (regs X1) k = SOME (Word ad))
      by (subst X1; cbn [regs set_regs]; rewrite FLOOKUP_UPDATE, Ea; destruct (decide (k = k)); [reflexivity|congruence]).
    assert (F2 : FLOOKUP (regs X1) rg = SOME v)
      by (subst X1; cbn [regs set_regs]; rewrite FLOOKUP_UPDATE; destruct (decide (k = rg)); [lia|exact Ev]).
    assert (D1 : ad IN mdomain X1) by exact Hd.
    rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_store0 rg k ad v X1 F1 F2 D1))).
    rewrite (evaluate_downshift k n (set_memory ((ad =+ v) (stackSem.memory X1)) X1) ad F1).
    f_equal. subst X1. apply state_ext_fw; stk_fields; try reflexivity.
    apply fmap_ext; intros key. rewrite !FLOOKUP_UPDATE. destruct (decide (k = key)) as [<-|]; [|reflexivity].
    rewrite Hk. f_equal. f_equal. rewrite <- Ea. wring.
Qed.

End StackCases2.

Section StackCases3.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Variables (jump : bool) (off : word a * word a) (k : N).

Lemma ev_stackstoreany_eq r rn (X : state a c ffi_t) :
  evaluate (StackStoreAny r rn, X) =
  if negb (use_stack X) then (SOME Error, X) else
  match get_var r X, get_var rn X with
  | SOME v, SOME (Word w) =>
      let i := (stack_space X + w2n (w >>> word_shift a)%w)%N in
      if andb (i <? LENGTH (stack X))%N (bool_decide ((w >>> word_shift a) << word_shift a = w)%w)
      then (NONE, set_stack (LUPDATE v i (stack X)) X)
      else (SOME Error, empty_env X)
  | _, _ => (SOME Error, empty_env X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_stackstoreany rg rn s1 r s2 t1 :
  evaluate (StackStoreAny rg rn, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (StackStoreAny rg rn : prog a) k = true -> cc_concl jump off k (StackStoreAny rg rn) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hb1 Hb2].
  apply N.ltb_lt in Hb1, Hb2.
  rewrite ev_stackstoreany_eq, (sr_use_stack _ _ _ _ _ H) in He. cbn [negb] in He.
  destruct (get_var rg s1) as [v|] eqn:Ev; [|injection He as <- <-; congruence].
  destruct (get_var rn s1) as [[w|]|] eqn:Ew; try (injection He as <- <-; congruence). cbv zeta in He.
  destruct (stack_space s1 + w2n (w >>> word_shift a)%w <? LENGTH (stack s1)) eqn:El;
    [|injection He as <- <-; congruence].
  destruct (bool_decide ((w >>> word_shift a) << word_shift a = w)%w) eqn:Ea;
    [|injection He as <- <-; congruence].
  cbn [andb] in He. injection He as <- <-. apply N.ltb_lt in El. apply bool_decide_spec in Ea.
  destruct (sr_stack_read jump off k _ _ _ H El) as (base & Hk1 & Hk & Hm & Hd).
  rewrite <- (sr_get_var _ _ _ _ _ _ H Hb1) in Ev. rewrite <- (sr_get_var _ _ _ _ _ _ H Hb2) in Ew.
  unfold get_var in Ev, Ew.
  set (idx := (stack_space s1 + w2n (w >>> word_shift a)%w)%N) in *.
  set (ad := (base + bytes_in_word * n2w idx)%w) in *.
  assert (Ead : ((base + bytes_in_word * n2w (stack_space s1)) + w)%w = ad)
    by (subst ad idx; rewrite WORD_ADD_COMM; exact (aligned_addr _ _ _ (sr_good _ _ _ _ _ H) Ea)).
  assert (R : state_rel jump off k (set_stack (LUPDATE v idx (stack s1)) s1)
                (set_memory ((ad =+ v) (stackSem.memory t1)) t1)).
  { subst idx. rewrite N.add_comm.
    apply (state_rel_stack_store jump off k s1 t1 (stack s1) (base + bytes_in_word * n2w (stack_space s1))%w
             (w2n (w >>> word_shift a)%w) ad v).
    split; [exact H|]. split; [reflexivity|]. split; [exact Hk|]. split; [lia|].
    subst ad. rewrite <- word_add_n2w. wring. }
  apply (cc_zero _ _ _ _ _ _ _ (set_memory ((ad =+ v) (stackSem.memory t1)) t1)); [|exact R].
  cbn [stack_remove.comp].
  rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_add_reg k k rn _ _ t1 Hk Ew))).
  set (X1 := set_var k (Word (base + bytes_in_word * n2w (stack_space s1) + w)%w) t1).
  assert (F1 : FLOOKUP (regs X1) k = SOME (Word ad)) by (subst X1; rewrite FLOOKUP_set_var_same, Ead; reflexivity).
  assert (F2 : FLOOKUP (regs X1) rg = SOME v) by (subst X1; rewrite FLOOKUP_set_var_other by lia; exact Ev).
  assert (D1 : ad IN mdomain X1) by exact Hd.
  rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_store0 rg k ad v X1 F1 F2 D1))).
  set (X2 := set_memory ((ad =+ v) (stackSem.memory X1)) X1).
  assert (F3 : FLOOKUP (regs X2) rn = SOME (Word w)) by (subst X2 X1; cbn [regs set_memory];
    rewrite FLOOKUP_set_var_other by lia; exact Ew).
  rewrite (ev_inst_some _ _ _ (inst_sub_reg k k rn ad w X2 F1 F3)).
  f_equal. subst X2 X1. apply state_ext_fw; stk_fields; try reflexivity.
  apply fmap_ext; intros key. rewrite !FLOOKUP_UPDATE. destruct (decide (k = key)) as [<-|]; [|reflexivity].
  rewrite Hk. f_equal. f_equal. rewrite <- Ead. wring.
Qed.

Lemma ev_stackgetsize_eq r (X : state a c ffi_t) :
  evaluate (StackGetSize r, X) =
  if negb (use_stack X) then (SOME Error, X) else (NONE, set_var r (Word (n2w (stack_space X))) X).
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma word_shift_lt (Hg : good_dimindex a) : w2n (n2w (word_shift a) : word a) = word_shift a /\ word_shift a < dimindex a.
Proof.
  unfold word_shift. destruct Hg as [E|E]; rewrite E; cbn [N.eqb]; rewrite w2n_n2w, dimword_pow, E; cbn; lia.
Qed.

Lemma word_sh_ws sh (w : word a) (Hg : good_dimindex a) :
  sh <> ast.Ror -> sh <> ast.Asr ->
  wordLang.word_sh sh w (w2n (n2w (word_shift a) : word a)) =
  Some (match sh with ast.Lsl => (w << word_shift a)%w | _ => (w >>> word_shift a)%w end).
Proof.
  intros H1 H2. destruct (word_shift_lt Hg) as [E L]. rewrite E. unfold wordLang.word_sh.
  replace (dimindex a <=? word_shift a) with false by (symmetry; apply N.leb_gt; exact L).
  rewrite Bool.andb_false_r. destruct sh; congruence.
Qed.

Lemma cc_stackgetsize rg s1 r s2 t1 :
  evaluate (StackGetSize rg, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (StackGetSize rg : prog a) k = true -> cc_concl jump off k (StackGetSize rg) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb; sr_bool.
  rewrite ev_stackgetsize_eq, (sr_use_stack _ _ _ _ _ H) in He. cbn [negb] in He. injection He as <- <-.
  apply (cc_zero _ _ _ _ _ _ _ (set_var rg (Word (n2w (stack_space s1))) t1));
    [|apply state_rel_set_var; split; [exact H|exact Hb]].
  destruct (state_rel_get_var_k _ _ _ _ _ H) as (base & Hk1 & Hc & Hl & Hk & _).
  unfold get_var in Hk1, Hk. pose proof (sr_good _ _ _ _ _ H) as Hg.
  pose proof (sr_ss _ _ _ _ _ H) as Hss.
  cbn [stack_remove.comp].
  assert (F1 : FLOOKUP (regs (set_var rg (Word (base + bytes_in_word * n2w (stack_space s1))%w) t1)) rg =
               SOME (Word (base + bytes_in_word * n2w (stack_space s1))%w)) by apply FLOOKUP_set_var_same.
  assert (F2 : FLOOKUP (regs (set_var rg (Word (base + bytes_in_word * n2w (stack_space s1))%w) t1)) (k + 1) =
               SOME (Word base)) by (rewrite FLOOKUP_set_var_other by lia; exact Hk1).
  assert (EAB : evaluate (Seq (stackLang.move rg k) (stackLang.sub_inst rg (k + 1)), t1) =
                (NONE, set_var rg (Word (base + bytes_in_word * n2w (stack_space s1) - base)%w)
                         (set_var rg (Word (base + bytes_in_word * n2w (stack_space s1))%w) t1))).
  { rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_move rg k _ t1 Hk))).
    exact (ev_inst_some _ _ _ (inst_sub_reg rg rg (k + 1) _ _ _ F1 F2)). }
  rewrite (ev_seq_none _ _ _ _ EAB).
  replace (base + bytes_in_word * n2w (stack_space s1) - base)%w with (bytes_in_word * n2w (stack_space s1) : word a)%w
    by wring.
  assert (Hsh : ((bytes_in_word * n2w (stack_space s1) : word a) >>> word_shift a)%w = n2w (stack_space s1)).
  { apply bytes_in_word_word_shift. split; [exact Hg|].
    rewrite w2n_n2w. destruct (good_dimindex_d Hg) as [Hd _]. rewrite Hd in Hl |- *.
    pose proof (N.Div0.mod_le (stack_space s1) (dimword a)).
    assert (dimindex a DIV 8 * (stack_space s1 MOD dimword a) <= dimindex a DIV 8 * LENGTH (stack s1))
      by (apply N.mul_le_mono_l; lia). lia. }
  rewrite (ev_inst_some _ _ _ (inst_shift_imm ast.Lsr rg rg (n2w (word_shift a)) _ _ _
             (FLOOKUP_set_var_same _ _ _) (word_sh_ws ast.Lsr _ Hg ltac:(discriminate) ltac:(discriminate)))).
  cbn beta iota. rewrite Hsh, !set_var_twice. reflexivity.
Qed.

Lemma ev_stacksetsize_eq r (X : state a c ffi_t) :
  evaluate (StackSetSize r, X) =
  if negb (use_stack X) then (SOME Error, X) else
  match get_var r X with
  | SOME (Word w) =>
      if (LENGTH (stack X) <=? w2n w)%N then (SOME Error, empty_env X)
      else (NONE, set_var r (Word (w << word_shift a)%w) (set_stack_space (w2n w) X))
  | _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_stacksetsize rg s1 r s2 t1 :
  evaluate (StackSetSize rg, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (StackSetSize rg : prog a) k = true -> cc_concl jump off k (StackSetSize rg) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb; sr_bool.
  rewrite ev_stacksetsize_eq, (sr_use_stack _ _ _ _ _ H) in He. cbn [negb] in He.
  destruct (get_var rg s1) as [[w|]|] eqn:Ew; try (injection He as <- <-; congruence).
  destruct (LENGTH (stack s1) <=? w2n w) eqn:El; injection He as <- <-; [congruence|]. apply N.leb_gt in El.
  destruct (state_rel_get_var_k _ _ _ _ _ H) as (base & Hk1 & Hc & Hl & Hk & _).
  unfold get_var in Hk1, Hk. pose proof (sr_good _ _ _ _ _ H) as Hg.
  rewrite <- (sr_get_var _ _ _ _ _ _ H Hb) in Ew. unfold get_var in Ew.
  assert (Hlsl : (w << word_shift a)%w = (bytes_in_word * n2w (w2n w))%w)
    by (rewrite (lsl_word_shift _ Hg), n2w_w2n; wring).
  set (t' := set_var rg (Word (w << word_shift a)%w) (set_var k (Word (base + bytes_in_word * n2w (w2n w))%w) t1)).
  apply (cc_zero _ _ _ _ _ _ _ t').
  - cbn [stack_remove.comp].
    rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_shift_imm ast.Lsl rg rg (n2w (word_shift a)) _ _ _
               Ew (word_sh_ws ast.Lsl _ Hg ltac:(discriminate) ltac:(discriminate))))).
    cbn beta iota.
    set (X1 := set_var rg (Word (w << word_shift a)%w) t1).
    assert (F1 : FLOOKUP (regs X1) (k + 1) = SOME (Word base)) by (subst X1; rewrite FLOOKUP_set_var_other by lia; exact Hk1).
    rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_move k (k + 1) _ X1 F1))).
    assert (F2 : FLOOKUP (regs (set_var k (Word base) X1)) k = SOME (Word base)) by apply FLOOKUP_set_var_same.
    assert (F3 : FLOOKUP (regs (set_var k (Word base) X1)) rg = SOME (Word (w << word_shift a)%w))
      by (rewrite FLOOKUP_set_var_other by lia; subst X1; apply FLOOKUP_set_var_same).
    rewrite (ev_inst_some _ _ _ (inst_add_reg k k rg _ _ _ F2 F3)).
    f_equal. subst t' X1. rewrite set_var_twice, Hlsl.
    apply state_ext_fw; stk_fields; try reflexivity. fmap_solve.
  - cbn [cc_post]. subst t'. apply state_rel_set_var. split; [|exact Hb].
    apply state_rel_set_k; [exact H|exact Hk1|lia].
Qed.

End StackCases3.

Section StackCases4.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Variables (jump : bool) (off : word a * word a) (k : N).

Lemma EL_app_l_N {A} `{Inhabited A} : forall (l1 l2 : list A) i, i < LENGTH l1 -> EL i (l1 ++ l2) = EL i l1.
Proof.
  induction l1 as [|x l1 IH]; intros l2 i Hi; [cbn in Hi; lia|].
  destruct (N.eq_dec i 0) as [->|Hi0]; [reflexivity|].
  replace i with (SUC (i - 1)) by lia. cbn [app]. rewrite !EL_SUC. cbn [TL].
  apply IH. rewrite LENGTH_cons_N in Hi. lia.
Qed.

Lemma sr_mem_W1 (M W1 W2 S L : (word a * word_loc a -> Prop) -> Prop) :
  STAR (STAR (STAR (STAR M W1) W2) S) L = STAR W1 (STAR M (STAR W2 (STAR S L))).
Proof. star_ac. Qed.

Lemma ev_bitmapload_eq r v (X : state a c ffi_t) :
  evaluate (BitmapLoad r v, X) =
  if orb (negb (use_stack X)) (r =? v)%N then (SOME Error, X) else
  match get_var v X with
  | SOME (Word w) =>
      if (LENGTH (bitmaps X) <=? w2n w)%N then (SOME Error, X)
      else (NONE, set_var r (Word (EL (w2n w) (bitmaps X))) X)
  | _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma sr_bitmapbase s t : state_rel jump off k s t ->
  exists ww, FLOOKUP (store s) BitmapBase = SOME (Word ww).
Proof.
  intros H; unfold state_rel in H; destruct_ands.
  match goal with Hx : is_true (is_SOME_Word _) |- _ => revert Hx end.
  unfold is_SOME_Word. destruct (FLOOKUP (store s) BitmapBase) as [[ww|]|]; intros Hx; try discriminate. eauto.
Qed.

Lemma cc_bitmapload rg v s1 r s2 t1 :
  evaluate (BitmapLoad rg v, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (BitmapLoad rg v : prog a) k = true -> cc_concl jump off k (BitmapLoad rg v) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hb1 Hb2].
  apply N.ltb_lt in Hb1, Hb2.
  rewrite ev_bitmapload_eq, (sr_use_stack _ _ _ _ _ H) in He. cbn [negb orb] in He.
  destruct (rg =? v) eqn:Erv; [injection He as <- <-; congruence|]. apply N.eqb_neq in Erv.
  destruct (get_var v s1) as [[w|]|] eqn:Ew; try (injection He as <- <-; congruence).
  destruct (LENGTH (bitmaps s1) <=? w2n w) eqn:El; injection He as <- <-; [congruence|]. apply N.leb_gt in El.
  destruct (sr_bitmapbase _ _ H) as (ww & Eww).
  destruct (state_rel_get_var_k _ _ _ _ _ H) as (base & Hk1 & _ & _ & _ & Hm).
  unfold get_var in Hk1. pose proof (sr_good _ _ _ _ _ H) as Hg.
  rewrite <- (sr_get_var _ _ _ _ _ _ H Hb2) in Ew. unfold get_var in Ew.
  apply (cc_zero _ _ _ _ _ _ _ (set_var rg (Word (EL (w2n w) (bitmaps s1))) t1));
    [|apply state_rel_set_var; split; [exact H|exact Hb1]].
  cbn [stack_remove.comp list_Seq].
  assert (Hmem : MEM BitmapBase stack_remove.store_list = true) by reflexivity.
  pose proof (mem_load_lemma BitmapBase s1 (Word ww) base t1 (conj Hmem (conj Eww Hm))) as Hld.
  rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_load rg (k + 1) _ base _ t1 Hk1 Hld))).
  set (X1 := set_var rg (Word ww) t1).
  assert (F1 : FLOOKUP (regs X1) rg = SOME (Word ww)) by apply FLOOKUP_set_var_same.
  assert (F2 : FLOOKUP (regs X1) v = SOME (Word w)) by (subst X1; rewrite FLOOKUP_set_var_other by lia; exact Ew).
  rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_add_reg rg rg v _ _ X1 F1 F2))).
  rewrite (ev_seq_none _ _ _ _ (ev_inst_some _ _ _ (inst_shift_imm ast.Lsl rg rg (n2w (word_shift a)) _ _ _
             (FLOOKUP_set_var_same _ _ _) (word_sh_ws ast.Lsl _ Hg ltac:(discriminate) ltac:(discriminate))))).
  cbn beta iota.
  rewrite Eww in Hm. cbn [the_SOME_Word] in Hm. rewrite sr_mem_W1 in Hm.
  assert (Hl : (w2n w < LENGTH (MAP Word (bitmaps s1) ++ MAP Word (wordSem.buffer_buffer (data_buffer s1))))%N)
    by (rewrite LENGTH_app_N, !LENGTH_length, !length_map, <- !LENGTH_length; lia).
  destruct (word_list_read _ _ _ _ _ (w2n w) Hm Hl) as [Er Ed].
  rewrite EL_app_l_N in Er by (rewrite LENGTH_length, length_map, <- LENGTH_length; exact El).
  rewrite EL_map_N in Er by exact El.
  assert (Ea : ((ww + w) << word_shift a)%w = ((ww << word_shift a) + bytes_in_word * n2w (w2n w))%w)
    by (rewrite WORD_ADD_LSL, (lsl_word_shift w Hg), n2w_w2n; wring).
  assert (M4 : mem_load ((ww + w) << word_shift a)%w
                 (set_var rg (Word ((ww + w) << word_shift a)%w) (set_var rg (Word (ww + w)%w) X1)) =
               SOME (Word (EL (w2n w) (bitmaps s1))))
    by (rewrite Ea; apply mem_load_of; assumption).
  rewrite (ev_inst_some _ _ _ (inst_load0 rg rg _ _ _ (FLOOKUP_set_var_same _ _ _) M4)).
  subst X1. rewrite !set_var_twice. reflexivity.
Qed.

End StackCases4.

Section DBW.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Variables (jump : bool) (off : word a * word a) (k : N).

Lemma ev_dbw_eq r1 r2 (X : state a c ffi_t) :
  evaluate (DataBufferWrite r1 r2, X) =
  if negb (use_stack X) then (SOME Error, X) else
  match get_var r1 X, get_var r2 X with
  | SOME (Word w1), SOME (Word w2) =>
      match wordSem.buffer_write (data_buffer X) w1 w2 with
      | SOME new_db => (NONE, set_data_buffer new_db X)
      | _ => (SOME Error, X)
      end
  | _, _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma STAR_emp_r' (p : (word a * word_loc a -> Prop) -> Prop) : STAR p emp = p.
Proof. rewrite STAR_COMM. apply STAR_emp_l. Qed.

Lemma dbw_rearr (M W O E S L : (word a * word_loc a -> Prop) -> Prop) :
  STAR (STAR (STAR (STAR M W) (STAR O E)) S) L = STAR O (STAR M (STAR W (STAR E (STAR S L)))).
Proof. star_ac. Qed.

Lemma dbw_rearr2 (M W O E S L : (word a * word_loc a -> Prop) -> Prop) :
  STAR (STAR (STAR (STAR M (STAR W O)) E) S) L = STAR O (STAR M (STAR W (STAR E (STAR S L)))).
Proof. star_ac. Qed.

Lemma cc_dbw r1 r2 s1 r s2 t1 :
  evaluate (DataBufferWrite r1 r2, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (DataBufferWrite r1 r2 : prog a) k = true -> cc_concl jump off k (DataBufferWrite r1 r2) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hb1 Hb2].
  apply N.ltb_lt in Hb1, Hb2.
  rewrite ev_dbw_eq, (sr_use_stack _ _ _ _ _ H) in He. cbn [negb] in He.
  destruct (get_var r1 s1) as [[w1|]|] eqn:E1; try (injection He as <- <-; congruence).
  destruct (get_var r2 s1) as [[w2|]|] eqn:E2; try (injection He as <- <-; congruence).
  destruct (wordSem.buffer_write (data_buffer s1) w1 w2) as [db|] eqn:Eb; injection He as <- <-; [|congruence].
  unfold wordSem.buffer_write in Eb.
  destruct (bool_decide _) eqn:Ep; [|discriminate Eb]. destruct (0 <? wordSem.space_left (data_buffer s1)) eqn:Esl;
    [|discriminate Eb]. cbn [andb] in Eb. injection Eb as <-.
  apply bool_decide_spec in Ep. apply N.ltb_lt in Esl.
  rewrite <- (sr_get_var _ _ _ _ _ _ H Hb1) in E1. rewrite <- (sr_get_var _ _ _ _ _ _ H Hb2) in E2.
  unfold get_var in E1, E2.
  (* unpack the state relation *)
  pose proof H as H'. unfold state_rel in H'; cbv zeta in H'; destruct_ands.
  destruct (FLOOKUP (regs t1) (k + 1)) as [[base|]|] eqn:Ebase; try contradiction. destruct_ands.
  set (bp := (the_SOME_Word (FLOOKUP (store s1) BitmapBase) << word_shift a)%w) in *.
  set (all := bitmaps s1 ++ wordSem.buffer_buffer (data_buffer s1)) in *.
  set (sl := wordSem.space_left (data_buffer s1)) in *.
  assert (Ew1 : w1 = (bp + bytes_in_word * n2w (LENGTH all))%w).
  { rewrite <- Ep. fold (bytes_in_word : word a).
    match goal with Hp : wordSem.position (data_buffer s1) = _ |- _ => rewrite Hp end.
    subst all. rewrite LENGTH_app_N, <- word_add_n2w. wring. }
  rewrite Ew1 in E1. clear Ep Ew1.
  set (A := (bp + bytes_in_word * n2w (LENGTH all))%w) in *.
  match goal with Hm : STAR _ (word_list base (stack s1)) (fun2set _) |- _ => rename Hm into Hmem end.
  replace sl with (SUC (sl - 1)) in Hmem by lia.
  rewrite (proj2 (word_list_exists_thm A (sl - 1))) in Hmem.
  rewrite (STAR_COMM (STAR (memory _ _) _) (SEP_EXISTS _)), !STAR_SEP_EXISTS_l in Hmem.
  apply SEP_EXISTS_THM in Hmem as [x Hmem].
  rewrite (STAR_COMM (STAR (one (A, x)) _) _), dbw_rearr in Hmem.
  destruct (sep_read _ _ _ _ _ Hmem) as [_ HA].
  pose proof (sep_write _ _ _ (Word w2) _ _ Hmem) as Hw.
  apply (cc_zero _ _ _ _ _ _ _ (set_memory ((A =+ Word w2) (stackSem.memory t1)) t1)).
  - cbn [stack_remove.comp]. apply ev_inst_some. apply inst_store0; assumption.
  - cbn [cc_post]. unfold state_rel; cbv zeta; stk_fields.
    repeat (split; [assumption|]). rewrite Ebase.
    repeat (split; [assumption|]).
    cbn [wordSem.buffer_buffer wordSem.space_left wordSem.position]. fold bp.
    rewrite !app_assoc. fold all. rewrite map_app, (word_list_APPEND (MAP Word all) (MAP Word [w2]) bp).
    cbn [map word_list]. rewrite STAR_emp_r'. rewrite LENGTH_length, length_map, <- LENGTH_length. fold A.
    replace (bp + bytes_in_word * n2w (LENGTH (all ++ [w2])))%w with (A + bytes_in_word)%w
      by (subst A; rewrite LENGTH_app_N; change (LENGTH [w2]) with 1; rewrite <- word_add_n2w; wring).
    rewrite dbw_rearr2. exact Hw.
Qed.

End DBW.


Section FFICase.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Variables (jump : bool) (off : word a * word a) (k : N).

Lemma ev_ffi_eq ffi_index ptr len ptr2 len2 ret (X : state a c ffi_t) :
  evaluate (FFI ffi_index ptr len ptr2 len2 ret, X) =
  match get_var len X, get_var ptr X, get_var len2 X, get_var ptr2 X with
  | SOME (Word w), SOME (Word w2), SOME (Word w3), SOME (Word w4) =>
      match read_bytearray w2 (w2n w) (wordSem.mem_load_byte_aux (stackSem.memory X) (mdomain X) (be X)),
            read_bytearray w4 (w2n w3) (wordSem.mem_load_byte_aux (stackSem.memory X) (mdomain X) (be X)) with
      | SOME bytes, SOME bytes2 =>
          match call_FFI (ffi X) (ExtCall ffi_index) bytes bytes2 with
          | FFI_final outcome => (SOME (FinalFFI outcome), X)
          | FFI_return new_ffi new_bytes =>
              let new_m := wordSem.write_bytearray w4 new_bytes (stackSem.memory X) (mdomain X) (be X) in
              (NONE, set_ffi new_ffi (set_fp_regs FEMPTY
                       (set_regs (DRESTRICT (regs X) (ffi_save_regs X)) (set_memory new_m X))))
          end
      | _, _ => (SOME Error, X)
      end
  | _, _, _, _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_ffi ffi_index ptr len ptr2 len2 ret s1 r s2 t1 :
  evaluate (FFI ffi_index ptr len ptr2 len2 ret, s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (FFI ffi_index ptr len ptr2 len2 ret : prog a) k = true ->
  cc_concl jump off k (FFI ffi_index ptr len ptr2 len2 ret) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb.
  apply andb_true_iff in Hb as [Hb Hret]. apply andb_true_iff in Hb as [Hb Hl2].
  apply andb_true_iff in Hb as [Hb Hp2]. apply andb_true_iff in Hb as [Hp Hl].
  apply N.ltb_lt in Hp, Hl, Hp2, Hl2.
  rewrite ev_ffi_eq in He.
  rewrite <- (sr_get_var _ _ _ _ _ _ H Hl), <- (sr_get_var _ _ _ _ _ _ H Hp),
    <- (sr_get_var _ _ _ _ _ _ H Hl2), <- (sr_get_var _ _ _ _ _ _ H Hp2) in He.
  destruct (get_var len t1) as [[w|]|] eqn:E1; cbv beta iota in He; try (injection He as <- <-; congruence).
  destruct (get_var ptr t1) as [[w2|]|] eqn:E2; cbv beta iota in He; try (injection He as <- <-; congruence).
  destruct (get_var len2 t1) as [[w3|]|] eqn:E3; cbv beta iota in He; try (injection He as <- <-; congruence).
  destruct (get_var ptr2 t1) as [[w4|]|] eqn:E4; cbv beta iota in He; try (injection He as <- <-; congruence).
  destruct (read_bytearray w2 (w2n w) (wordSem.mem_load_byte_aux (stackSem.memory s1) (mdomain s1) (be s1)))
    as [bytes|] eqn:R1; cbv beta iota in He; [|injection He as <- <-; congruence].
  destruct (read_bytearray w4 (w2n w3) (wordSem.mem_load_byte_aux (stackSem.memory s1) (mdomain s1) (be s1)))
    as [bytes2|] eqn:R2; cbv beta iota in He; [|injection He as <- <-; congruence].
  pose proof (read_bytearray_IMP_read_bytearray _ _ _ _ _ _ _ _ (conj H R1)) as R1'.
  pose proof (read_bytearray_IMP_read_bytearray _ _ _ _ _ _ _ _ (conj H R2)) as R2'.
  destruct (call_FFI (ffi s1) (ExtCall ffi_index) bytes bytes2) as [nf nb|outcome] eqn:Ec;
    injection He as <- <-.
  - cbv zeta.
    apply (cc_zero _ _ _ _ _ _ _ (set_ffi nf (set_fp_regs FEMPTY (set_regs (DRESTRICT (regs t1) (ffi_save_regs t1))
             (set_memory (wordSem.write_bytearray w4 nb (stackSem.memory t1) (mdomain t1) (be t1)) t1))))).
    + cbn [stack_remove.comp]. rewrite ev_ffi_eq, E1, E2, E3, E4, R1', R2', (sr_ffi _ _ _ _ _ H), Ec. reflexivity.
    + cbn [cc_post]. pose proof (call_FFI_LENGTH _ _ _ _ _ _ Ec) as Hlen.
      pose proof (read_bytearray_LENGTH _ _ _ _ R2) as Hlen2.
      unfold state_rel in *; cbv zeta in *; stk_fields. destruct_ands.
      rewrite !FLOOKUP_DRESTRICT.
      assert (Hs : forall x, x IN (k INSERT (k + 1 INSERT (k + 2 INSERT {}))) -> x IN ffi_save_regs t1) by assumption.
      destruct (classical_dec (k + 2 IN ffi_save_regs t1)) as [_|Hn]; [|exfalso; apply Hn, Hs; right; right; left; reflexivity].
      destruct (classical_dec (k + 1 IN ffi_save_regs t1)) as [_|Hn]; [|exfalso; apply Hn, Hs; right; left; reflexivity].
      destruct (classical_dec (k IN ffi_save_regs t1)) as [_|Hn]; [|exfalso; apply Hn, Hs; left; reflexivity].
      repeat (split; [first [assumption|reflexivity]|]).
      split; [intros n Hn; rewrite !FLOOKUP_DRESTRICT;
              match goal with Hf : ffi_save_regs t1 = ffi_save_regs s1 |- _ => rewrite Hf end;
              destruct (classical_dec _); [auto|reflexivity]|].
      repeat (split; [first [assumption|reflexivity]|]).
      destruct (FLOOKUP (regs t1) (k + 1)) as [[base|]|]; try contradiction. destruct_ands.
      repeat (split; [first [assumption|reflexivity]|]).
      rewrite sr_mem_assoc in *.
      match goal with Hbe : be t1 = be s1 |- _ => rewrite Hbe end.
      apply (write_bytearray_lemma nb w4 (stackSem.memory s1) (mdomain s1) (be s1) bytes2).
      split; [assumption|]. rewrite Hlen, Hlen2. exact R2.
  - apply (cc_zero _ _ _ _ _ _ _ t1).
    + cbn [stack_remove.comp]. rewrite ev_ffi_eq, E1, E2, E3, E4, R1', R2', (sr_ffi _ _ _ _ _ H), Ec. reflexivity.
    + exact (sr_ffi _ _ _ _ _ H).
Qed.

End FFICase.

Section ShMemCase.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Variables (jump : bool) (off : word a * word a) (k : N).

Lemma sh_mem_op_rel op r (ad : word a) s t res s' :
  state_rel jump off k s t -> r < k -> sh_mem_op op r ad s = (res, s') -> res <> SOME Error ->
  exists t', sh_mem_op op r ad t = (res, t') /\ ffi t' = ffi s' /\ (res = NONE -> state_rel jump off k s' t').
Proof.
  intros H Hr E Hn. pose proof (sr_ffi _ _ _ _ _ H) as Hf. pose proof (sr_sh_mdomain _ _ _ _ _ H) as Hd.
  pose proof (sr_get_var _ _ _ _ _ _ H Hr) as Hg.
  destruct op; cbn [sh_mem_op] in E |- *;
    unfold sh_mem_load, sh_mem_store, sh_mem_load_byte, sh_mem_store_byte, sh_mem_load16, sh_mem_store16,
      sh_mem_load32, sh_mem_store32 in E |- *;
    rewrite ?Hg, ?Hd, ?Hf;
    repeat match type of E with
    | context [match ?x with _ => _ end] => let Ex := fresh "Ex" in destruct x eqn:Ex; cbv beta iota in E
    | context [if ?x then _ else _] => let Ex := fresh "Ex" in destruct x eqn:Ex; cbv beta iota in E
    end;
    injection E as <- <-; try congruence;
    eexists; (split; [reflexivity|]); (split; [cbn [ffi set_ffi set_regs]; first [reflexivity|exact Hf]|]);
    intros Hres;
    first [ discriminate Hres
          | apply state_rel_set_ffi, H
          | apply state_rel_set_ffi; change (set_regs (regs s |+ (r, ?v)) s) with (set_var r v s);
            change (set_regs (regs t |+ (r, ?v)) t) with (set_var r v t);
            apply state_rel_set_var; split; [exact H|exact Hr] ].
Qed.

Lemma ev_shmemop_eq op r ad w (X : state a c ffi_t) :
  evaluate (ShMemOp op r (Addr ad w), X) =
  match word_exp X (wordLang.Op asm.Add [wordLang.Var ad; wordLang.Const w]) with
  | SOME ad' => if (clock X =? 0) then (SOME TimeOut, empty_env X) else sh_mem_op op r ad' (dec_clock X)
  | _ => (SOME Error, X)
  end.
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma cc_shmemop op rg ad w s1 r s2 t1 :
  evaluate (ShMemOp op rg (Addr ad w), s1) = (r, s2) -> r <> SOME Error -> state_rel jump off k s1 t1 ->
  reg_bound (ShMemOp op rg (Addr ad w) : prog a) k = true -> cc_concl jump off k (ShMemOp op rg (Addr ad w)) r s2 t1.
Proof.
  intros He Hr H Hb. cbn [reg_bound] in Hb. apply andb_true_iff in Hb as [Hb1 Hb2]. apply N.ltb_lt in Hb1, Hb2.
  rewrite ev_shmemop_eq in He. rewrite <- (sr_exp_addr _ _ _ _ _ _ _ H Hb2) in He.
  destruct (word_exp t1 (wordLang.Op asm.Add [wordLang.Var ad; wordLang.Const w])) as [ad'|] eqn:Ea;
    [|injection He as <- <-; congruence].
  rewrite <- (sr_clock _ _ _ _ _ H) in He.
  destruct (clock t1 =? 0) eqn:Ec.
  - injection He as <- <-. apply (cc_zero _ _ _ _ _ _ _ (empty_env t1)).
    + cbn [stack_remove.comp]. rewrite ev_shmemop_eq, Ea, Ec. reflexivity.
    + exact (sr_ffi _ _ _ _ _ H).
  - destruct (sh_mem_op_rel op rg ad' _ _ r s2 (state_rel_dec_clock _ _ _ _ _ H) Hb1 He Hr) as (t' & Et & Hf & Hs).
    apply (cc_zero _ _ _ _ _ _ _ t').
    + cbn [stack_remove.comp]. rewrite ev_shmemop_eq, Ea, Ec. exact Et.
    + destruct r as [[]|]; cbn [cc_post]; try exact Hf; try (exfalso; apply Hr; reflexivity); try (apply Hs; reflexivity).
      all: exfalso; revert He; unfold sh_mem_op, sh_mem_load, sh_mem_store, sh_mem_load_byte, sh_mem_store_byte,
             sh_mem_load16, sh_mem_store16, sh_mem_load32, sh_mem_store32; destruct op;
           repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; cbv beta iota;
           intros E; injection E; intros; discriminate.
Qed.

End ShMemCase.

