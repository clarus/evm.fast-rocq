(** Quantitative adaptation of Galette crep_to_loopProof. See crep.py. *)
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

Section Measures.
Context {a : N} {ffi_t : Type}.
Implicit Types (s t u : crepSem.state a ffi_t) (p q : crepLang.prog a).
Fixpoint comparisons (e : crepLang.exp a) : N :=
 match e with
 | crepLang.Load x | crepLang.LoadByte x | crepLang.Load32 x => comparisons x
 | crepLang.Op _ xs | crepLang.Crepop _ xs =>
    fold_right (fun v n => comparisons v + n) 0 xs
 | crepLang.Cmp _ x y => comparisons x + comparisons y + 1
 | crepLang.Shift _ x y => comparisons x + comparisons y
 | _ => 0
 end.
Definition countList (es : list (crepLang.exp a)) :=
 fold_right (fun v n => comparisons v + n) 0 es.
(** k is the cost of the continuation. Early exits discard it. *)
Fixpoint need p (k : N) : N :=
 match p with
 | crepLang.Dec _ e x => comparisons e + need x k
 | crepLang.Assign _ e | crepLang.StoreGlob _ e | crepLang.ShMem _ _ e => comparisons e + k
 | crepLang.Store x y | crepLang.StoreByte x y | crepLang.Store32 x y =>
    comparisons x + comparisons y + k
 | crepLang.Seq x y => need x (need y k)
 | crepLang.If e x y => comparisons e + N.max (need x (k+1)) (need y (k+1))
 | crepLang.While e x => comparisons e + 2 + k
 | crepLang.Return es => countList es
 | crepLang.Raise _ | crepLang.Break _ | crepLang.Continue _ => 0
 | crepLang.Call h _ es => countList es +
     match h with Some (_,Some (_,x)) => N.max k (need x (k+2))
                | Some _ => k | _ => 0 end
 | _ => k
 end.
Fixpoint ceiling p : N :=
 match p with
 | crepLang.Seq x y | crepLang.If _ x y => N.max (ceiling x) (ceiling y)
 | crepLang.Dec _ _ x | crepLang.Call (Some (_,Some (_,x))) _ _ => ceiling x
 | crepLang.While e x => N.max (ceiling x) (comparisons e + need x 0)
 | _ => 0
 end.
Definition weight p := N.max (need p 0) (ceiling p).
Definition prices m s := forall name args p,
 FLOOKUP (crepSem.code s) name = Some (args,p) -> weight p <= m.
Definition resume (r : option (crepSem.result a)) k := match r with None => k | _ => 0 end.
Definition credit p s r t cost := forall m k, ceiling p <= m -> prices m s ->
 cost + resume r k + (m+1)*crepSem.clock t <= need p k + (m+1)*crepSem.clock s.
Lemma unchanged p s r t cost : crepSem.clock t <= crepSem.clock s ->
 (forall k, cost+resume r k <= need p k) -> credit p s r t cost.
Proof. intros H G m k _ _. apply N.add_le_mono;[apply G|apply N.mul_le_mono_l,H]. Qed.
Lemma carry m p s r t : crepSem.evaluate (p,s) = (r,t) -> prices m s -> prices m t.
Proof. intros E G. unfold prices. rewrite (crepProps.evaluate_code_invariant _ _ _ _ E). exact G. Qed.
End Measures.
