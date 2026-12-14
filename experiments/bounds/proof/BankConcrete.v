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
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require Import FrontendCrep FrontendLoops.
From Candidate Require Import CrepWeight BankWeight BankStart.
Open Scope hol_string_scope.
Definition main := strlit "main".
Definition isa := asm.ISA riscv_target.riscv_config.
Definition cx := mk_ctxt isa FEMPTY (make_funcs crep) 0.
Definition valid (d : mlstring * (list N * crepLang.prog 64)) :=
 let p := crep_arith.simp_prog (snd (snd d)) in
 ((need p 0 <=? bank (fst d)) && (ceiling p <=? 35))%bool.
Lemma price_limit : Forall (fun d => covered 35 (fst d) (crep_arith.simp_prog (snd (snd d)))) crep.
Proof.
 assert (A : forallb valid crep = true) by (vm_cast_no_check (eq_refl true)).
 apply Forall_forall. intros d D. pose proof (proj1 (forallb_forall _ _) A _ D) as T.
 unfold valid in T. apply Bool.andb_true_iff in T as [B C].
 split;apply N.leb_le;assumption.
Qed.
Lemma unique_names : ALL_DISTINCT (MAP FST crep) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma main_lookup : FLOOKUP (make_funcs crep) main = Some (64,0).
Proof. vm_cast_no_check (eq_refl (Some (64,0))). Qed.
Lemma main_body : exists p, ALOOKUP crep main = Some ([],p).
Proof.
 set (p:=snd (snd (hd (main,([], @crepLang.Skip 64)) crep))).
 exists p. vm_cast_no_check (eq_refl (Some ((@nil N),p))).
Qed.
Lemma main_location : find_lab cx main = 64.
Proof. unfold find_lab, cx. cbn [mk_ctxt funcs]. rewrite main_lookup. reflexivity. Qed.
Lemma concrete_code : code_rel2 cx (alist_to_fmap crep) (fromAList loops).
Proof.
 rewrite <- loops_eq. destruct main_body as (p&Q).
 apply (mk_ctxt_code_imp_code_rel2 _ _ main p). split;[exact unique_names|exact Q].
Qed.
Local Opaque crep loops.
Theorem improved_crep_to_loop {F} (s u : crepSem.state 64 F)
 (t : loopSem.state 64 F) res :
 crepSem.evaluate (crepLang.Call None main [],s) = (res,u) ->
 res <> Some crepSem.Error ->
 state_rel s t ->
 mem_rel (crepSem.memory s) (memory t) (crepSem.memaddrs s) ->
 globals_rel (crepSem.globals s) (globals t) ->
 crepSem.locals s = FEMPTY ->
 crepSem.code s = alist_to_fmap crep -> code t = fromAList loops ->
 exists k v, k + 36 * crepSem.clock u <= 37 * crepSem.clock s /\
 evaluate (loopLang.Call None (Some 64) [] None,set_clock k t) =
       (crep_to_loopProof.nc_res res,v) /\
 state_rel u v.
Proof.
 intros E N S M G L B C.
 destruct main_body as (p&Q). destruct S as (S1&S2&S3&S4&S5&S6&S7).
 destruct (crep_entry_price 35 cx _ _ main s res u t crep 64 p price_limit concrete_code E)
   as (k&r&v&A&T&U&Z).
 - repeat split;assumption.
 - rewrite main_location;exact main_lookup.
 - split;[exact main_location|]. split;[exact B|]. split;[reflexivity|]. split;[exact Q|].
   split;[intros x y n m (Hx&_); discriminate|intros v m Hv;discriminate].
 - unfold main;rewrite main_zero;lia.
 - exact N.
 - change (N.max 35 35+1) with 36 in A. exists (clock t+k),v. split;[lia|]. rewrite main_location in T. rewrite Z in T.
   split;[exact T|exact U].
Qed.
Print Assumptions improved_crep_to_loop.
