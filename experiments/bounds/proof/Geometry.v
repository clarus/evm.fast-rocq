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


From Galette.cakeml.compiler.backend.proofs Require Import stack_removeProof.

From InitE.InitE Require Import Parameters SourceSemantics.
From Candidate Require Import Prepared InitKnown.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
Definition lo : word 64 := n2w sourceBase.
Definition mid : word 64 := n2w stackStart.
Definition hi : word 64 := n2w ramEnd.
Definition afterStore : word 64 := (((mid + - n2w 1 * lo) >>> (word_shift 64 + 1) << (word_shift 64 + 1)) + lo +
                       bytes_in_word * n2w (LENGTH stack_remove.store_list))%w.

Definition slots := ((stackStart-sourceBase)/8-globalsWords).
Definition stackCells := (stackSize/8-48).
Definition half := (stackStart-sourceBase)/16.
Lemma range :
 (lo + n2w stack_remove.max_stack_alloc * bytes_in_word <=+ mid /\
 mid <=+ hi - n2w stack_remove.max_stack_alloc * bytes_in_word /\
 (w2n (- n2w 1 * lo + mid) <= mh * w2n (bytes_in_word : word 64))%N /\
 (w2n (bytes_in_word : word 64) * mh < dimword 64)%N)%w.
Proof. repeat split;vm_compute;intuition congruence. Qed.
Lemma limits : get_stack_heap_limit mh (lo,(mid,hi)) = (stackCells,half).
Proof. vm_cast_no_check (eq_refl (stackCells,half)). Qed.
Lemma bytes : (n2w half * bytes_in_word : word 64)%w = n2w ((stackStart-sourceBase)/2).
Proof. vm_cast_no_check (eq_refl (n2w ((stackStart-sourceBase)/2) : word 64)). Qed.
Lemma count :
 w2n (afterStore - lo)%w DIV (dimindex 64 DIV 8) - LENGTH stack_remove.store_list =
 slots + globalsWords.
Proof. vm_cast_no_check (eq_refl (slots+globalsWords)). Qed.
Lemma fits : 3801 <= stackCells.
Proof. vm_compute;intuition congruence. Qed.
Lemma territory :
 addresses lo (w2n (afterStore - lo)%w DIV (dimindex 64 DIV 8) - LENGTH stack_remove.store_list) =
 ordinaryDomain UNION free.
Proof.
 rewrite count. change (pan_globalsProof.addresses lo (slots+globalsWords) = ordinaryDomain UNION free).
 rewrite pan_globalsProof.addresses_split.
 assert (D:(lo + bytes_in_word * n2w slots)%w = (n2w heapEnd: word 64)) by
    (vm_cast_no_check (eq_refl (n2w heapEnd:word 64))).
 rewrite D. reflexivity.
Qed.
Eval vm_compute in (stackCells,half,slots).
