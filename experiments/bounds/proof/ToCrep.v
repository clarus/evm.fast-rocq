(** Finite clocks through pan_to_crep, adapted from the pinned Galette proofs by early.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require Import panLang pan_common crepLang pan_to_crep.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake.semantics Require Import pan_commonProps crepSem crepProps.
From Galette.cakeml.pancake.proofs Require crep_to_loopProof crep_inlineProof.
Import crep_to_loopProof(semantics_run_res(..)).
Import panSem(word_lab(..), shape_of, flatten).
Open Scope N_scope.
Local Open Scope fmap_scope.
From Galette.cakeml.pancake.proofs Require Import pan_to_crepProof.
From Candidate Require Import Ending.
Ltac pcbn :=
  cbn [panSem.locals panSem.globals panSem.structs panSem.code panSem.eshapes panSem.memory
       panSem.memaddrs panSem.sh_memaddrs panSem.clock panSem.be panSem.ffi panSem.base_addr
       panSem.top_addr panSem.set_locals panSem.set_globals panSem.set_structs panSem.set_memory
       panSem.set_clock panSem.set_ffi panSem.set_var panSem.empty_locals panSem.dec_clock
       panSem.set_code panSem.set_eshapes] in *.

Ltac ccbn :=
  cbn [locals globals code memory memaddrs sh_memaddrs clock be ffi base_addr top_addr
       set_locals set_memory set_clock set_ffi set_code set_globals dec_clock empty_locals
       set_var] in *.

Ltac srel H :=
  let H' := fresh "Hsr" in pose proof H as H'; unfold state_rel in *; pcbn; ccbn;
  destruct H' as (? & ? & ? & ? & ? & ? & ? & ? & ? & ?); csplit; try assumption; try congruence.


Section SemanticsProof.
Context {a : N} {ffi_t : Type}.
Definition crepDone (t : state a ffi_t) start k o ev :=
 exists r u, evaluate (crepLang.Call None start [],set_clock k t)=(r,u) /\
   (match r with Some (Return _) => o=Success | Some (FinalFFI f)=>o=FFI_outcome f|_=>False end) /\
   io_events (ffi u)=ev.
Theorem crep_clock :
  forall (s : panSem.state a ffi_t) (t : state a ffi_t) (pan_code : list (decl a)) start k o ev,
    state_rel s t /\
    ALL_DISTINCT (MAP FST (functions pan_code)) /\
    panSem.code s = alist_to_fmap (functions pan_code) /\
    code t = alist_to_fmap (compile_to_crep pan_code) /\
    panSem.locals s = FEMPTY /\
    EVERY (panProps.localised_prog ∘ FST ∘ SND ∘ SND) (functions pan_code) /\
    size_of_eids pan_code < dimword a /\
    FDOM (panSem.eshapes s) = FDOM (get_eids_from_decls pan_code) /\
    done_at s start k o ev -> crepDone t start k o ev.
Proof.
  intros s t pan_code start k o ev (Hs & Hd & Hsc & Htc & Hsl & Hloc & Hsz & Hfd & Hsem).
  set (nctxt := mk_ctxt FEMPTY (make_funcs (functions pan_code)) 0 (get_eids_from_decls pan_code)).
  assert (Hcr : code_rel nctxt (panSem.code s) (code t))
    by (rewrite Hsc, Htc; apply mk_ctxt_code_imp_code_rel; split; assumption).
  assert (Her : excp_rel (eids nctxt) (panSem.eshapes s))
    by (apply get_eids_imp_excp_rel; split; assumption).
  assert (Hlr : locals_rel nctxt (panSem.locals s) (locals t)) by (rewrite Hsl; apply mk_ctxt_imp_locals_rel).

  unfold done_at in Hsem. cbv zeta in Hsem.
  destruct (panSem.evaluate (panLang.Call NONE start [], panSem.set_clock k s)) as [q u] eqn:E.
  destruct Hsem as [R B]. assert (Hq : q<>Some panSem.Error) by (apply (no_error _ _ R)).
  destruct (pc_compile_correct (panLang.Call NONE start []) (panSem.set_clock k s) q u (set_clock k t) nctxt)
    as (res1 & t1 & E1 & Hs1 & _ & _ & Hpost).
  { split; [exact E|]. split; [exact Hq|]. split; [srel Hs|]. pcbn; ccbn. csplit; try assumption.
    reflexivity. }
  cbn [compile MAP List.map FLAT List.concat] in E1.
  pose proof Hs1 as (_ & _ & _ & _ & _ & _ & _ & Hff1 & _).
  exists res1,t1. split;[exact E1|]. split;[|rewrite <- Hff1; exact B].
  cbn [fst] in R.
  destruct q as [[| | | |rv|e0 ev0|f]|];try contradiction;try subst res1;try exact R.
  all: destruct Hpost as [-> _];exact R.
Qed.
End SemanticsProof.


Section DeclsProof.
Context {a : N} {ffi_t : Type}.

(*! HOL "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "decs_stcnames_lemma" *)
Local Theorem decs_stcnames_lemma : forall ctxt (code : list (decl a)),
  EVERY (fun d => is_function d || is_exn_decl d) code ->
  panSem.decs_stcnames ctxt code = SOME ctxt.
Proof.
  intros ctxt code H. apply panProps.decs_stcnames_only_functions.
  unfold is_true in *. rewrite EVERY_Forall in *. eapply Forall_impl; [|exact H].
  intros d. unfold is_true. destruct d; cbn; congruence.
Qed.

Lemma FDOM_FEMPTY_FUPDATE_LIST {K V} `{EqDecision K} (l : list (K * V)) k :
  FDOM (FEMPTY |++ l) k <-> In k (map fst l).
Proof.
  unfold FDOM. rewrite flookup_fupdate_list. cbn [FLOOKUP].
  destruct (ALOOKUP (REVERSE l) k) eqn:E.
  - split; [intros _|intros _; discriminate]. apply ALOOKUP_In, in_rev in E.
    exact (in_map fst _ _ E).
  - apply ALOOKUP_None_iff in E. split; [intros C; contradiction|]. intros Hin. exfalso. apply E.
    rewrite map_rev. apply (proj1 (in_rev _ _)). exact Hin.
Qed.

Lemma map_fst_MAP2_pair {K V} (ks : list K) (vs : list V) :
  LENGTH ks = LENGTH vs -> map fst (MAP2 (fun x y => (x, y)) ks vs) = ks.
Proof.
  revert vs; induction ks as [|k ks IH]; intros [|v vs] Hl; cbn [LENGTH] in Hl; try lia; [reflexivity|].
  cbn [MAP2 map fst]. f_equal. apply IH. lia.
Qed.

(*! HOL "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "decls_clock" *)
Theorem decls_clock :
  forall (s : panSem.state a ffi_t) (t : state a ffi_t) (pan_code : list (decl a)) start ticks o ev,
    state_rel (panSem.set_structs [] s) t /\
    ALL_DISTINCT (MAP FST (functions pan_code)) /\
    panSem.code s = FEMPTY /\
    code t = alist_to_fmap (compile_to_crep pan_code) /\
    panSem.locals s = FEMPTY /\
    panSem.eshapes s = FEMPTY /\
    EVERY (panProps.localised_prog ∘ FST ∘ SND ∘ SND) (functions pan_code) /\
    EVERY (fun x => is_function x || is_exn_decl x) pan_code /\
    size_of_eids pan_code < dimword a /\
    launched s start pan_code ticks o ev -> crepDone t start ticks o ev.
Proof.
  intros s t pan_code start ticks o ev (Hs & Hd & Hsc & Htc & Hsl & Hse & Hloc & Hfe & Hsz & Hsem).
  unfold launched in Hsem. rewrite decs_stcnames_lemma in * by exact Hfe.
  destruct (panSem.evaluate_decls (panSem.set_structs [] s) pan_code) as [s'|] eqn:Ed; [|contradiction].
  rewrite (panProps.evaluate_decls_only_funs_and_exn_decls _ _ _ (conj Hfe Ed)) in Hsem.
  cbn [panSem.set_structs panSem.eshapes panSem.code] in Hsem. rewrite Hsc, Hse in Hsem.
  refine (crep_clock _ _ pan_code _ _ _ _ (conj _ (conj Hd (conj _ (conj Htc (conj _ (conj Hloc (conj Hsz (conj _ Hsem))))))))); pcbn; cbn [panSem.set_eshapes panSem.set_code panSem.set_structs
    panSem.eshapes panSem.code panSem.locals].
  
  { unfold state_rel in *. pcbn. cbn [panSem.set_eshapes panSem.set_code panSem.set_structs] in *.
    pcbn. exact Hs. }
  { apply fmap_ext. intros k. rewrite FLOOKUP_FEMPTY_FUPDATE_LIST_distinct, FLOOKUP_alist_to_fmap; [reflexivity|].
    apply ALL_DISTINCT_iff. exact Hd. }
  { exact Hsl. }
  apply functional_extensionality. intros k. apply propositional_extensionality.
  rewrite FDOM_FEMPTY_FUPDATE_LIST. unfold get_eids_from_decls. cbv zeta. unfold FDOM.
  rewrite FLOOKUP_alist_to_fmap. split.
  - intros Hin E. apply ALOOKUP_None_iff in E. apply E.
    rewrite map_fst_MAP2_pair by (rewrite LENGTH_GENLIST'; reflexivity). exact Hin.
  - intros Hn. destruct (in_dec (fun x y => decide (x = y)) k (map fst (exceptions pan_code))) as [Hin|Hnin];
      [exact Hin|]. exfalso. apply Hn. apply ALOOKUP_None_iff.
    rewrite map_fst_MAP2_pair by (rewrite LENGTH_GENLIST'; reflexivity). exact Hnin.
Qed.

End DeclsProof.
