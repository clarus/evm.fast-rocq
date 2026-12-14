From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.finite_maps Require sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.floating_point Require Import binary_ieee machine_ieee.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics Require fpSem ast.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang stack_names.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem backendProps stackProps.
Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, gc_fun_type, mem_load_byte_aux,
  mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Import stack_names (find_name, ri_find_name, inst_find_name, dest_find_name, prog_comp, names_ok).
Open Scope N_scope.

From Galette.cakeml.compiler.backend Require stack_remove.
From Galette.cakeml.compiler.backend.proofs Require Import stack_namesProof.
From Candidate Require Import RemovedAll.
From Candidate Require RemovedBase RawBar.


From Galette.cakeml.compiler.backend Require stack_rawcall stack_alloc lab_to_target.
From Galette.HOL.src.finite_maps Require Import sptree.
From Candidate Require Import ExactFront ExactStackPrice WLink.
From Candidate Require Named RawBounds WReal.


From Candidate Require Import StackLink RawLimit.
From Candidate Require RawCallsPrice.
Definition fast_pipeline (s z:Stack) :=
 exists sz xs rest gc d init f rename,
  let r := raw_state xs s in
  let a := RawBar.tr rest gc d (regs r) r in
  raw_conditions xs s /\ Safe sz s /\ RawBar.CI rest d r /\ remove_conditions a init /\
  Named.can_rename f rename init /\ z = rename_state rename f init.
Theorem fast_transfer (s z:Stack) n r u :
 fast_pipeline s z -> evaluate (entry_call 64,set_clock n s) = (r,u) -> r <> Some Error ->
 exists j v, 2*j <= 3*n+2 /\
  evaluate (entry_call 0,set_clock j z) = (r,v) /\ ffi v = ffi u.
Proof.
 intros (sz&xs&rest&gc&d&init&f&rename&A&SafeS&B&(gen&limit&k&off&t&L&R&D&I)&N&->) E H.
 destruct (RawCallsPrice.raw_entry sz xs s 64 A SafeS n r u E H) as (j&b&J&F&Fb).
 destruct (RawBar.alloc_start rest gc d _ _ _ _ _ B F H) as (c&G&Fc).
 destruct (RemovedAll.remove_entry off k _ _ _ _ _ R L G H) as (w&Q&Fw).
 pose proof (Named.initial_step gen limit k init _ _ _ _ D I Q) as Init.
 destruct (Named.rename_entry _ _ _ _ _ _ N Init) as (v&Y&Fv).
 exists (j+1),v. split;[lia|]. split;[assumption|congruence].
Qed.
