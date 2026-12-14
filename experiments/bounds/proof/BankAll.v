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
From Candidate Require Import CrepWeight BankWeight CrepExpr BankLeaf BankStore BankBranch BankLoop BankCall.
Section NCompile.
Context {a : N} {ffi_t : Type}.
Implicit Types (s : crepSem.state a ffi_t) (t : loopSem.state a ffi_t).

Ltac crep_step H := rewrite crep_unfold in H; cbn [crepSem.evaluate_body] in H;
  unfold crepSem.fcl in H; rewrite ?crepSem.fix_clock_evaluate in H; cbn beta in H.

Theorem priced_ncompile_correct : forall (v : crepLang.prog a) (v1 : crepSem.state a ffi_t) res s1
    (t : loopSem.state a ffi_t) ctxt l,
  crepSem.evaluate (v, v1) = (res, s1) /\ res <> SOME crepSem.Error /\
  state_rel v1 t /\ mem_rel (crepSem.memory v1) (memory t) (crepSem.memaddrs v1) /\
  globals_rel (crepSem.globals v1) (globals t) /\
  code_rel ctxt (crepSem.code v1) (code t) /\
  locals_rel ctxt l (crepSem.locals v1) (locals t) ->
  exists ck res1 t1, credit v v1 res s1 ck /\
    evaluate (compile ctxt l v, set_clock (clock t + ck) t) = (res1, t1) /\
    state_rel s1 t1 /\ mem_rel (crepSem.memory s1) (memory t1) (crepSem.memaddrs s1) /\
    globals_rel (crepSem.globals s1) (globals t1) /\
    code_rel ctxt (crepSem.code s1) (code t1) /\
    res1 = match res with
           | NONE => NONE
           | SOME (crepSem.Break n) => SOME (Break n)
           | SOME (crepSem.Continue n) => SOME (Continue n)
           | SOME (crepSem.Return vs) => SOME (Result (MAP wlab_wloc vs))
           | SOME (crepSem.Exception eid) => SOME (Exception (Word eid))
           | SOME crepSem.TimeOut => SOME TimeOut
           | SOME (crepSem.FinalFFI f) => SOME (FinalFFI f)
           | SOME crepSem.Error => SOME Error
           end /\
    match res with
    | NONE => locals_rel ctxt l (crepSem.locals s1) (locals t1)
    | SOME (crepSem.Break n) => locals_rel ctxt l (crepSem.locals s1) (locals t1)
    | SOME (crepSem.Continue n) => locals_rel ctxt l (crepSem.locals s1) (locals t1)
    | SOME (crepSem.Return vs) => True
    | SOME crepSem.Error => False
    | _ => True
    end.
Proof.
  intros v v1 res s1 t ctxt l (H & Hne & R1 & R2 & R3 & R4 & R5).
  assert (G : forall x : crepLang.prog a * crepSem.state a ffi_t, priced_nc_P (fst x) (snd x)).
  { intros x; induction x as [[v0 s0] IH] using (well_founded_induction crepSem.eval_lt_wf).
    assert (IH' : forall p' s', crepSem.eval_lt (p', s') (v0, s0) -> priced_nc_P p' s')
      by (intros p' s' Hlt; exact (IH (p', s') Hlt)).
    cbn [fst snd]. destruct v0.
    - apply priced_nc_Skip.
    - apply priced_nc_Dec; exact IH'.
    - apply priced_nc_Assign.
    - apply priced_nc_Primitive.
    - apply priced_nc_Store.
    - apply priced_nc_Store32.
    - apply priced_nc_StoreByte.
    - apply priced_nc_StoreGlob.
    - apply priced_nc_Seq; exact IH'.
    - apply priced_nc_If; exact IH'.
    - apply priced_nc_While; exact IH'.
    - apply priced_nc_Break.
    - apply priced_nc_Continue.
    - apply priced_nc_Call; exact IH'.
    - apply priced_nc_ExtCall.
    - apply priced_nc_Raise.
    - apply priced_nc_Return.
    - apply priced_nc_ShMem.
    - apply priced_nc_Tick. }
  exact (G (v, v1) res s1 t ctxt l H Hne (conj R1 (conj R2 (conj R3 (conj R4 R5))))).
Qed.

(*! HOL "cakeml/pancake/proofs/crep_to_loopProofScript.sml" "priced_ocompile_correct" *)
Theorem priced_ocompile_correct : forall (p : crepLang.prog a) (s : crepSem.state a ffi_t) res s1
    (t : loopSem.state a ffi_t) ctxt l,
  crepSem.evaluate (p, s) = (res, s1) /\ state_rel s t /\
  mem_rel (crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
  globals_rel (crepSem.globals s) (globals t) /\ code_rel ctxt (crepSem.code s) (code t) /\
  locals_rel ctxt l (crepSem.locals s) (locals t) /\ res <> SOME crepSem.Error /\
  (forall n, res <> SOME (crepSem.Break n)) /\
  (forall n, res <> SOME (crepSem.Continue n)) /\ res <> NONE ->
  exists ck res1 t1, credit p s res s1 ck /\
    evaluate (ocompile ctxt l p, set_clock (clock t + ck) t) = (res1, t1) /\
    state_rel s1 t1 /\ mem_rel (crepSem.memory s1) (memory t1) (crepSem.memaddrs s1) /\
    globals_rel (crepSem.globals s1) (globals t1) /\
    code_rel ctxt (crepSem.code s1) (code t1) /\
    match res with
    | NONE => False
    | SOME crepSem.Error => False
    | SOME crepSem.TimeOut => res1 = SOME TimeOut
    | SOME (crepSem.Break n) => False
    | SOME (crepSem.Continue n) => False
    | SOME (crepSem.Return v) => res1 = SOME (Result (MAP wlab_wloc v))
    | SOME (crepSem.Exception eid) => res1 = SOME (Exception (Word eid))
    | SOME (crepSem.FinalFFI f) => res1 = SOME (FinalFFI f)
    end.
Proof.
  intros p s res s1 t ctxt l (H & R1 & R2 & R3 & R4 & R5 & He & Hb & Hc & Hn).
  destruct (priced_ncompile_correct p s res s1 t ctxt l (conj H (conj He (conj R1 (conj R2 (conj R3 (conj R4 R5)))))))
    as (ck & res1 & t1 & Bill & T & S1 & S2 & S3 & S4 & Eq & _).
  exists ck, res1, t1. split;[exact Bill|]. split.
  - unfold ocompile. cbv beta. apply loop_liveProof.optimise_correct.
    split; [exact T|]. subst res1.
    destruct res as [[]|]; cbn; try congruence;
      try (exfalso; eapply Hb; reflexivity); try (exfalso; eapply Hc; reflexivity);
      repeat split; intros; discriminate.
  - split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
    subst res1. destruct res as [[]|]; cbn; try reflexivity; try congruence;
      try (eapply Hb; reflexivity); try (eapply Hc; reflexivity).
Qed.


End NCompile.
