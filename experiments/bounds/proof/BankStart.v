(** Quantitative adaptation of Galette crep_to_loopProof. See bank.py and crep.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte bitstring.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
Import wordLang(word_loc(..)).
From Galette.cakeml.pancake Require Import pan_common crepLang loopLang crep_to_loop.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps.
From Galette.cakeml.pancake.semantics Require Import pan_commonProps loopSem loopProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof.
Open Scope N_scope.

From Galette.cakeml.pancake.proofs Require Import crep_to_loopProof.
From Candidate Require Import CrepWeight BankWeight BankLeaf BankAll.
Section NCompile.
Context {a : N} {ffi_t : Type}.
Implicit Types (s : crepSem.state a ffi_t) (t : loopSem.state a ffi_t).

Theorem crep_entry_price : forall bound nctxt s_code t_code start
    (s : crepSem.state a ffi_t) res s' (t : loopSem.state a ffi_t)
    (crep_code : list (mlstring * (list N * crepLang.prog a))) lc prog,
  Forall (fun d => covered bound (fst d) (crep_arith.simp_prog (snd (snd d)))) crep_code ->
  code_rel2 nctxt s_code t_code ->
  crepSem.evaluate (crepLang.Call NONE start [], s) = (res, s') ->
  crepSem.be s = be t /\ crepSem.sh_memaddrs s = sh_mdomain t /\
  crepSem.memaddrs s = mdomain t /\ crepSem.clock s = clock t /\
  crepSem.ffi s = ffi t /\ crepSem.base_addr s = base_addr t /\
  crepSem.top_addr s = top_addr t /\
  mem_rel (crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
  globals_rel (crepSem.globals s) (globals t) /\
  crepSem.locals s = FEMPTY /\
  crepSem.code s = s_code /\ code t = t_code ->
  FLOOKUP (make_funcs crep_code) start = SOME (find_lab nctxt start, 0) ->
  find_lab nctxt start = lc /\
  crepSem.code s = alist_to_fmap crep_code /\
  funcs nctxt = make_funcs crep_code /\
  ALOOKUP crep_code start = SOME ([], prog) /\
  distinct_vars (vars nctxt) /\ ctxt_max (vmax nctxt) (vars nctxt) ->
  bank start <= 36 ->
  res <> SOME crepSem.Error ->
  exists k res' t', k + (N.max 35 bound+1)*crepSem.clock s' <= (N.max 35 bound+1)*crepSem.clock s /\
    evaluate (Call NONE (SOME (find_lab nctxt start)) [] NONE, set_clock (clock t + k) t) =
      (res', t') /\
    state_rel s' t' /\
    res' = match res with
           | NONE => NONE
           | SOME (crepSem.Break n) => SOME (Break n)
           | SOME (crepSem.Continue n) => SOME (Continue n)
           | SOME (crepSem.Return vs) => SOME (Result (MAP wlab_wloc vs))
           | SOME (crepSem.Exception eid) => SOME (Exception (Word eid))
           | SOME crepSem.TimeOut => SOME TimeOut
           | SOME (crepSem.FinalFFI f) => SOME (FinalFFI f)
           | SOME crepSem.Error => SOME Error
           end.
Proof.
  intros bound nctxt s_code t_code start s res s' t crep_code lc prog Under Hc He
    (Hbe & Hsh & Hmd & Hck & Hff & Hba & Hta & Hm & Hg & Hl & Hsc & Htc) _ (_ & Cs & _ & _ & Hd & Hmx) Low Hne.
  pose proof (crep_arithProof.simp_prog_correct _ _ _ _ He Hne) as Hs. cbn in Hs.
  set (m := FMAP_MAP2 (fun '(s0, (n, p)) => (n, crep_arith.simp_prog p))) in Hs.
  destruct (priced_ncompile_correct (crepLang.Call NONE start []) (crepSem.set_code (m (crepSem.code s)) s)
              res (crepSem.set_code (m (crepSem.code s')) s') t nctxt LN)
    as (ck & res1 & t1 & Bill & T & S1 & _ & _ & _ & Eq & _).
  { split; [exact Hs|]. split; [exact Hne|].
    split; [repeat split; assumption|]. split; [exact Hm|]. split; [exact Hg|].
    split; [cbn [crepSem.set_code crepSem.code]; rewrite Hsc, Htc; exact Hc|].
    split; [exact Hd|]. split; [exact Hmx|]. split.
    - intros k Hk. unfold pred_set.IN in Hk. cbn in Hk. contradiction.
    - intros vn v Hv. cbn [crepSem.set_code crepSem.locals] in Hv. rewrite Hl in Hv. discriminate. }
  exists ck, res1, t1. split.
  { assert (Pri : prices bound (crepSem.set_code (m (crepSem.code s)) s)).
    { intros x ns p H. cbn [crepSem.code crepSem.set_code] in H.
      unfold m in H. rewrite Cs,FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
      destruct (ALOOKUP crep_code x) as [[args b]|] eqn:Q;[|discriminate].
      cbn in H. injection H as <- <-.
      apply ALOOKUP_In in Q. exact (proj1 (Forall_forall _ _) Under _ Q). }
    specialize (Bill bound 0 (N.le_0_l _) Pri).
    cbn [crepSem.clock crepSem.set_code need countList fold_right] in Bill. lia. }
  split.
  - cbn [compile compile_exps] in T.
    match type of T with context [gen_temps ?x ?y] => change (gen_temps x y) with (@nil N) in T end.
    cbn [MAP2 app nested_seq] in T.
    rewrite evaluate_Seq_Skip in T. exact T.
  - split; [exact S1|exact Eq].
Qed.

End NCompile.
