From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.rich_list Require Import lastn.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.misc.misc Require Import fromList2.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require stackLang.
Import stackLang(store_name(..)).
From Galette.cakeml.compiler.backend Require Import backend_common wordLang.
From Galette.cakeml.compiler.backend.semantics Require Import wordSem wordConvs.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts clock code.
From Galette.cakeml.pancake Require loopLang panLang.
From Galette.cakeml.pancake Require Import loop_to_word.
From Galette.cakeml.pancake.semantics Require loopSem loopProps.
From Galette.cakeml.pancake.proofs Require crep_to_loopProof.
Open Scope N_scope.
From Galette.cakeml.pancake.proofs Require Import loop_to_wordProof.
Open Scope N_scope.
Section Transfer.
Context {c F : Type}.
Definition pending (s : loopSem.state 64 F) (t : state 64 c F) :=
 state_rel s t /\ isEmpty (loopSem.locals s) /\ lookup 0 (locals t) = Some (Loc 1 0).
Definition completed (r : option (loopSem.result 64)) o :=
 (exists vs, r = Some (loopSem.Result vs) /\ o = Success) \/
 (exists f, r = Some (loopSem.FinalFFI f) /\ o = FFI_outcome f).
Lemma loop_word k n s t u res o :
 pending s t ->
 loopSem.evaluate (loopLang.Call None (Some n) [] None,loopSem.set_clock k s) = (res,u) ->
 completed res o ->
 exists q v, evaluate (wordLang.Call None (Some n) [0] None,set_clock k t) = (q,v) /\
  word_res_map q = crep_to_loopProof.CompleteResult o /\ ffi v = loopSem.ffi u.
Proof.
 intros (Hs&He&H0) E C.
 assert (Hres : res <> Some loopSem.Error).
 { destruct C as [(vs&->&_)|(f&->&_)];discriminate. }
 assert (Hl : locals_rel (@LN N) (loopSem.locals (loopSem.set_clock k s)) (locals (set_clock k t))).
 { cbn [loopSem.locals loopSem.set_clock locals set_clock].
   destruct (loopSem.locals s); try discriminate He.
   split; [split; [intros; exact Logic.I|intros x y [Hx _]; destruct Hx]|].
   split; intros ? ? D; discriminate D. }
 destruct (compile_correct (loopLang.Call None (Some n) [] None) (loopSem.set_clock k s) res u
                (set_clock k t) LN (Loc 1 0) (0,0))
      as (v & q & Ev & Hf & Hp).
 { split; [exact E|]. split; [exact Hres|]. split; [apply state_rel_with_clock, Hs|].
   split; [exact Hl|]. split; [exact H0|]. split; [right;reflexivity|]. split; [cbn; discriminate|].
   intros x Hx; destruct Hx. }
 exists q,v. split;[exact Ev|]. split;[|exact Hf].
 destruct C as [(vs&->&->)|(f&->&->)].
 - destruct Hp as (_&->&_). cbn [word_res_map]. rewrite bd_true by reflexivity. reflexivity.
 - rewrite Hp. reflexivity.
Qed.
End Transfer.
