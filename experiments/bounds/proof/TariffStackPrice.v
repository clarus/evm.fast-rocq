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
Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
  mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Definition premium (k:N) : N := if k =? 151 then 712 else if k =? 154 then 3506 else if k =? 235 then 3733 else if k =? 237 then 3757 else if k =? 238 then 12 else if k =? 240 then 3649 else if k =? 242 then 108 else if k =? 243 then 71 else if k =? 257 then 263 else if k =? 259 then 1431 else if k =? 260 then 402 else if k =? 261 then 343 else if k =? 262 then 452 else if k =? 263 then 373 else if k =? 264 then 314 else if k =? 266 then 117 else if k =? 267 then 1717 else if k =? 704 then 449 else 0.
Definition toll (dest:N+N) := match dest with inl n => premium n | inr _ => 3757 end.

Lemma toll_bound n : premium n <= 3757.
Proof. unfold premium;repeat match goal with |- context[if ?b then _ else _] => destruct b end;lia. Qed.
Fixpoint units {a} (p : prog a) : N :=
 match p with
 | Seq x y => units x + units y
 | If _ _ _ x y => 2 + N.max (units x) (units y)
 | Loop x => units x
 | Call ret dest hand => toll dest + 2 + N.max
     (match ret with Some (x,_) => units x | _ => 0 end)
     (match hand with Some (x,_) => units x | _ => 0 end)
 | RawCall d | JumpLower _ _ d => premium d + 1
 | Skip => 0
 | FFI _ _ _ _ _ _ | stackLang.Install _ _ _ _ _ => 2
 | _ => 1
 end.

Fixpoint depth {a} (p:prog a) : N :=
 match p with
 | Seq x y | If _ _ _ x y => N.max (depth x) (depth y)
 | Loop x => N.max (units x) (depth x)
 | Call ret _ hand => N.max
     (match ret with Some (x,_) => depth x | _ => 0 end)
     (match hand with Some (x,_) => depth x | _ => 0 end)
 | _ => 0 end.
Section Counting.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s t u : stackSem.state a c ffi_t) (p q : prog a).

Definition Fits m (src : sptree.spt (prog a)) :=
 forall k p, lookup k src = Some p -> units p <= m + premium k /\ depth p <= m.
Lemma inherited m d (ds : list (sptree.spt (prog a))) :
 Fits m (FOLDL sptree.union d ds) -> Fits m d.
Proof.
 revert d. induction ds as [|x ds IH]; [auto|].
 intros d A k p G. specialize (IH _ A k p).
 rewrite lookup_union,G in IH. apply IH;reflexivity.
Qed.
Lemma passed m p s r t : evaluate (p,s) = (r,t) -> Fits m (code t) -> Fits m (code s).
Proof.
 intros E H. destruct (evaluate_code_bitmaps _ _ _ _ E) as (n&_&D&_).
 rewrite D in H. eapply inherited;exact H.
Qed.
Definition Charge p s t cost := forall m,
 depth p <= m -> Fits m (code t) ->
 cost + m * clock t <= units p + m * clock s.
Lemma small p s t cost : clock t <= clock s -> cost <= units p -> Charge p s t cost.
Proof. intros H G m _ _. apply N.add_le_mono; [assumption|apply N.mul_le_mono_l,H]. Qed.
Lemma seq_pay p q s t u r k l :
 evaluate (q,t) = (r,u) -> Charge p s t k -> Charge q t u l ->
 Charge (Seq p q) s u (k+l).
Proof.
 intros E H G m B T. cbn [depth units] in B |- *.
 specialize (H m ltac:(lia) (passed _ _ _ _ _ E T)).
 specialize (G m ltac:(lia) T). lia.
Qed.
Lemma loop_pay p s t u k l r :
 clock t <> 0 -> evaluate (Loop p,dec_clock t) = (r,u) ->
 Charge p s t k -> Charge (Loop p) (dec_clock t) u l ->
 Charge (Loop p) s u (k+l).
Proof.
 intros H E A B m W T. specialize (B m W T).
 cbn [depth] in W. specialize (A m ltac:(lia) (passed _ _ _ _ _ E T)).
 cbn [units clock dec_clock set_clock] in B |- *.
 nia.
Qed.

Lemma loop_entry p s t k : Charge p s t k -> Charge (Loop p) s t k.
Proof. intros A m W T. cbn [depth] in W. exact (A m ltac:(lia) T). Qed.
Lemma via dest s q loc : find_code dest (regs s) (code s) = Some q ->
 lookup loc (code s) = Some q ->
 exists j, lookup j (code s) = Some q /\ premium j <= toll dest.
Proof.
 intros A B. destruct dest as [d|r].
 - exists d. split;[exact A|reflexivity].
 - exists loc. split;[exact B|apply toll_bound].
Qed.
Lemma nested_pay p q s t u v k l cost loc r r' :
 clock s <> 0 -> clock s = clock t ->
 lookup loc (code t) = Some q -> evaluate (q,dec_clock t) = (r,u) ->
 forall h, evaluate (h,u) = (r',v) ->
 cost + units h + premium loc <= units p -> depth h <= depth p ->
 Charge q (dec_clock t) u k -> Charge h u v l -> Charge p s v (cost+k+l).
Proof.
 intros H G L E h A D Z K R m W T.
 pose proof (passed _ _ _ _ _ A T) as U.
 pose proof (passed _ _ _ _ _ E U loc q L) as J.
 destruct J as [J DJ]. specialize (K m DJ U). specialize (R m ltac:(lia) T).
 cbn [clock dec_clock set_clock] in K. nia.
Qed.
Lemma tail_pay p q s t u k cost loc r :
 clock s <> 0 -> clock s = clock t ->
 lookup loc (code t) = Some q -> evaluate (q,dec_clock t) = (r,u) ->
 cost + premium loc <= units p -> Charge q (dec_clock t) u k -> Charge p s u (cost+k).
Proof.
 intros H G L E D K m W T.
 pose proof (passed _ _ _ _ _ E T loc q L) as J.
 destruct J as [J DJ]. specialize (K m DJ T). cbn [clock dec_clock set_clock] in K. nia.
Qed.
End Counting.
