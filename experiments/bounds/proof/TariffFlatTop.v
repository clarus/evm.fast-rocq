(** Quantitative adaptation of Galette stack_to_labProof at the pinned revision. See stack.py. *)
From Galette Require Import Base Classical.
From Stdlib Require Import Setoid.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.floating_point Require Import binary_ieee machine_ieee.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics Require fpSem.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.encoders.asm Require asmSem.
From Galette.cakeml.compiler.backend Require Import backend_common labLang.
From Galette.cakeml.compiler.backend.semantics Require Import labSem labProps.
From Galette.cakeml.compiler.backend Require Import stack_to_lab.
From Galette.cakeml.compiler.backend Require Import stackLang.
From Galette.cakeml.compiler.backend Require wordLang stack_alloc stack_remove stack_names
  stack_rawcall data_to_word bvl_to_bvi.
From Galette.cakeml.compiler.backend.semantics Require wordSem targetSem backendProps.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof
  stack_namesProof stack_rawcallProof word_gcFunctions.
From Galette.cakeml.compiler.backend.proofs Require lab_filterProof.
Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
  mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


From Candidate Require Import FlattenSupport.
From Candidate Require Import TariffStackPrice.
From Candidate Require Import TariffFlatLeaf TariffFlatComplete.
Section FlattenCorrectThm.
Context {a : N} {c ffi_t : Type}.

(*! HOL "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "flatten_cost" *)
Theorem flatten_cost : forall (prog : prog a) (s1 : stackSem.state a c ffi_t) t r s2 n l cs bs
    (t1 : labSem.state a c ffi_t),
  evaluate (prog, s1) = (r, s2) /\ r <> SOME Error /\
  state_rel s1 t1 /\
  call_args prog (ptr_reg t1) (len_reg t1) (ptr2_reg t1) (len2_reg t1) (link_reg t1) /\
  code_installed (pc t1) (append (FST (flatten t prog n l cs bs))) (labSem.code t1) /\
  EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1))) (cs ++ bs ++ [0]) ->
  exists ck t2, Charge prog s1 s2 ck /\
    match halt_view r with
    | SOME res =>
        labSem.evaluate (labSem.set_clock (labSem.clock t1 + ck) t1) = (res, t2) /\
        labSem.ffi t2 = ffi s2
    | NONE =>
        (forall ck1, labSem.evaluate (labSem.set_clock (labSem.clock t1 + ck + ck1) t1) =
                     labSem.evaluate (labSem.set_clock (labSem.clock t2 + ck1) t2)) /\
        len_reg t2 = len_reg t1 /\
        ptr_reg t2 = ptr_reg t1 /\
        len2_reg t2 = len2_reg t1 /\
        ptr2_reg t2 = ptr2_reg t1 /\
        link_reg t2 = link_reg t1 /\
        isPREFIX (labSem.code t1) (labSem.code t2) /\
        match OPTION_MAP (fun w => result_view w n cs bs) r with
        | NONE =>
            pc t2 = pc t1 + LENGTH (FILTER (negb ∘ is_Label)
                                      (append (FST (flatten t prog n l cs bs)))) /\
            state_rel s2 t2
        | SOME (Vloc n1 n2) =>
            (forall n, IS_SOME (lookup n (code s2)) -> IS_SOME (loc_to_pc n 0 (labSem.code t2))) /\
            forall w, loc_to_pc n1 n2 (labSem.code t2) = SOME w -> w = pc t2 /\ state_rel s2 t2
        | SOME (Vcont n1 n2) =>
            state_rel s2 t2 /\
            code_installed (pc t2) [LabAsm (Jump (Lab n1 n2)) (n2w 0) [] 0] (labSem.code t2)
        | SOME Vtimeout => labSem.ffi t2 = ffi s2 /\ labSem.clock t2 = 0
        | _ => False
        end
    end.
Proof.
  intros prog s1 t r s2 n l cs bs t1 (He & Hr & Hs & Hca & Hci & Hev).
  exact (budget_all (prog, s1) t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev).
Qed.


Theorem flatten_halt (p : prog a) s t r s' n l cs bs
 (u : labSem.state a c ffi_t) m result :
 evaluate (p,s) = (r,s') -> r <> Some Error -> halt_view r = Some result ->
 state_rel s u ->
 call_args p (ptr_reg u) (len_reg u) (ptr2_reg u) (len2_reg u) (link_reg u) ->
 code_installed (pc u) (append (FST (flatten t p n l cs bs))) (labSem.code u) ->
 EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code u))) (cs ++ bs ++ [0]) ->
 depth p <= m -> Fits m (code s') ->
 exists k v, k + m*clock s' <= units p + (m+1)*clock s /\
     labSem.evaluate (labSem.set_clock k u) = (result,v) /\
     labSem.ffi v = ffi s'.
Proof.
 intros E N H S A I L B T.
 destruct (budget_all (p,s) t r s' n l cs bs u E N S A I L) as (k&v&P&G).
 cbn [fst snd] in P. specialize (P m B T).
 unfold fc_post in G. rewrite H in G.
 exists (labSem.clock u + k),v. split;[rewrite (sr_clock _ _ S);nia|exact G].
Qed.
End FlattenCorrectThm.
Print Assumptions flatten_halt.
