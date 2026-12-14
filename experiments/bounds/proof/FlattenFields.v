(** Finite clocks through pan_structs, adapted from the pinned Galette proofs by early.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.pancake Require Import panLang pan_structs.
From Galette.cakeml.pancake.semantics Require Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
From Galette.cakeml.pancake.proofs Require Import pan_structsProof.
From Candidate Require Import Ending.
Section Semantics.
Context {a : N} {ffi_t : Type}.
Implicit Types s t : state a ffi_t.
Theorem convert_budget : forall s start ctxt k o ev,
  semantics s start <> Fail /\
  pan_structs.structs ctxt = MAP (fun '(nm, info) => (nm, fields info)) (structs s) /\
  locals s = FEMPTY /\
  FEVERY (fun '(nm, v0) => is_true (v_flds_ok (structs s) v0)) (globals s) /\
  FEVERY (fun '(nm, v0) => is_true (is_wf_shape_v (structs s) v0)) (globals s) /\
  pan_structs.locals ctxt = [] /\
  alist_to_fmap (pan_structs.globals ctxt) = FMAP_MAP2 (shape_of ∘ SND) (globals s) /\
  struct_infos_ok (structs s) ->
  done_at s start k o ev -> done_at (convert_s ctxt s) start k o ev.
Proof.
  intros s start ctxt k o ev (Hsem & Hst & Hl & Hf & Hw & Hcl & Hg & Hok).
  unfold done_at. cbv zeta.
  destruct (evaluate (TailCall start [], set_clock k s)) as [r st] eqn:E.
  assert (Hr : r <> SOME Error).
  { intros ->. apply Hsem. unfold semantics. destruct (classical_dec _) as [_|Hn]; [reflexivity|].
    exfalso; apply Hn. exists k. rewrite E. exact Logic.I. }
  destruct (compile_correct (TailCall start []) (set_clock k s) r st ctxt) as (T & _).
  { state_cbn. rewrite Hl. split; [exact E|split; [exact Hst|split; [apply FEVERY_FEMPTY|]]].
    split; [exact Hf|split; [apply FEVERY_FEMPTY|split; [exact Hw|split; [exact Hok|]]]].
    split; [rewrite Hcl, FMAP_MAP2_FEMPTY; apply fmap_ext; intros; reflexivity|split; [exact Hg|exact Hr]]. }
  cbn [compile compile_exps] in T. rewrite convert_s_set_clock in T. rewrite T. intros [A B]. split;[|exact B].
  destruct r as [[| | | |rv|eid exn|f]|];try contradiction;exact A.
Qed.

End Semantics.
Theorem flatten_fields : forall {a ffi_t} (s : state a ffi_t) start (code : list (decl a)) k o ev,
  semantics_decls s start code <> Fail /\
  locals s = FEMPTY /\ panSem.code s = FEMPTY /\ globals s = FEMPTY ->
  launched s start code k o ev ->
  launched
    (set_eshapes (FMAP_MAP2 (fun '(eid, sh) =>
       compile_shape (pan_structs.structs (get_names {| pan_structs.structs := []; pan_structs.locals := ARB;
                                                         pan_structs.globals := ARB |} code)) sh)
       (eshapes s)) s)
    start (compile_top code) k o ev.
Proof.
  intros a ffi_t s start code k o ev (Hsem & Hl & Hc & Hg).
  unfold semantics_decls in Hsem; unfold launched.
  destruct (decs_stcnames [] code) as [res|] eqn:Ed; [|contradiction].
  destruct (evaluate_decls (set_structs res s) code) as [s'|] eqn:Ev; [|contradiction].
  unfold compile_top. cbv zeta. rewrite decs_stcnames_compile_decs.
  set (nm_ctxt := get_names {| pan_structs.structs := []; pan_structs.locals := [];
                               pan_structs.globals := [] |} code).
  assert (Hnm : nm_ctxt = {| pan_structs.structs := MAP (fun '(nm, info) => (nm, fields info)) res;
                             pan_structs.locals := []; pan_structs.globals := [] |})
    by (apply (decs_stcnames_to_get_names [] code res); split; [exact Ed|reflexivity]).
  assert (Hok : struct_infos_ok res).
  { apply (decs_stcnames_infos_ok [] code res nm_ctxt). split; [exact Ed|].
    unfold struct_infos_ok; cbn. repeat split. intros i nm info [Hi _]. cbn in Hi; lia. }
  destruct (compile_decs nm_ctxt code) as [decs' ctxt'] eqn:Ec. cbn [FST fst].
  destruct (compile_decls_correct s' (set_structs res s) code nm_ctxt decs' ctxt') as [T (gb & Hc' & R)].
  { state_cbn. rewrite Hnm, Hg. cbn [pan_structs.structs pan_structs.locals pan_structs.globals].
    split; [exact Ev|split; [reflexivity|split; [reflexivity|split; [exact Hok|]]]].
    split; [apply FEVERY_FEMPTY|split; [apply FEVERY_FEMPTY|split; [|]]].
    - rewrite FMAP_MAP2_FEMPTY. apply fmap_ext; intros; reflexivity.
    - rewrite <- Hnm. exact Ec. }
  state_cbn. destruct R as (R1 & R2 & R3 & R4 & R5).
  replace (set_structs [] (set_eshapes _ s)) with (convert_s ctxt' (set_structs res s)).
  - rewrite T.
    apply convert_budget. rewrite R3, R4, Hc', Hnm. state_cbn. cbn [pan_structs.structs pan_structs.locals pan_structs.globals].
    split; [exact Hsem|split; [reflexivity|split; [exact Hl|split; [exact R1|]]]].
    split; [exact R2|split; [reflexivity|split; [exact R5|exact Hok]]].
  - pose proof (compile_decs_structs _ _ _ _ Ec) as Hs'. rewrite Hnm in Hs'. cbn in Hs'.
    assert (Hgn : pan_structs.structs (get_names {| pan_structs.structs := []; pan_structs.locals := ARB;
                    pan_structs.globals := ARB |} code) = MAP (fun '(nm, info) => (nm, fields info)) res)
      by (apply (decs_stcnames_get_names_structs [] code res); [exact Ed|reflexivity]).
    rewrite Hgn. unfold convert_s, set_structs, set_eshapes. state_cbn. rewrite Hl, Hg, Hc, Hs'.
    rewrite !FMAP_MAP2_FEMPTY. unfold convert_code. rewrite FMAP_MAP2_FEMPTY. reflexivity.
Qed.

