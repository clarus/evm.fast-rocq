From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
Definition binding (d : decl 64) :=
 match d with Function f => Some (params f,(body f,fun_decl_return f)) | _ => None end.
Theorem copy_binding : FLOOKUP installed (strlit "memcpy") = binding guestFn_memcpy.
Proof. exact (eq_refl (binding guestFn_memcpy) <:
  FLOOKUP installed (strlit "memcpy") = binding guestFn_memcpy). Qed.
Theorem zero_binding : FLOOKUP installed (strlit "memzero") = binding guestFn_memzero.
Proof. exact (eq_refl (binding guestFn_memzero) <:
  FLOOKUP installed (strlit "memzero") = binding guestFn_memzero). Qed.

Local Opaque installed.
Section Witness.
Context {F : Type}.
Lemma unit_call env f args n :
 (forall (s : state 64 F) vs q lc ret,
  code s = env -> OPT_MMAP (eval s) args = Some vs ->
  lookup_code env f vs = Some (q,(lc,ret)) ->
  clock (dec_clock s) <= n+clock (snd (evaluate (q,set_locals lc (dec_clock s))))) ->
 @Cost F env (Call (Some (None,None)) f args) (1+n).
Proof.
 intros A s H. rewrite evaluate_unfold; cbn [evaluate_body].
 destruct (OPT_MMAP _ _) as [vs|] eqn:G; [|cbn;lia].
 rewrite H. destruct (lookup_code _ _ _) as [[q [lc ret]]|] eqn:L; [|cbn;lia].
 destruct (clock s =? 0); [cbn [snd clock set_locals empty_locals]; lia|].
 specialize (A _ _ _ _ _ H G L). rewrite fix_clock_evaluate.
 destruct (evaluate (q,_)) as [[v|] st]; [destruct v|];
 cbn [snd clock set_locals empty_locals dec_clock set_clock] in *; try lia.
 destruct (negb _); cbn [clock snd set_locals]; lia.
Qed.
Lemma copy_call e d n : n+32 < 2^64 ->
 @Cost F installed (Call (Some (None,None)) (strlit "memcpy") [e;d;panLang.Const (n2w n)]) (1+n).
Proof.
 intros B. apply unit_call. intros s vs q lc ret C G L.
 cbn [OPT_MMAP] in G. destruct (eval s e), (eval s d); [|discriminate G|discriminate G|discriminate G].
 injection G as V; subst vs.
 unfold lookup_code in L. rewrite copy_binding in L.
 cbn [binding guestFn_memcpy] in L.
 destruct (_ && _)%bool eqn:HH in L; [|discriminate L].
 injection L as A D R; subst q lc ret.
 match goal with |- context[evaluate (_,?v)] => apply (@copy_linear F v n) end; [reflexivity|exact B].
Qed.
Lemma zero_call e n : n+32 < 2^64 ->
 @Cost F installed (Call (Some (None,None)) (strlit "memzero") [e;panLang.Const (n2w n)]) (1+n).
Proof.
 intros B. apply unit_call. intros s vs q lc ret C G L.
 cbn [OPT_MMAP] in G. destruct (eval s e); [|discriminate G].
 injection G as V; subst vs.
 unfold lookup_code in L. rewrite zero_binding in L.
 cbn [binding guestFn_memzero] in L.
 destruct (_ && _)%bool eqn:HH in L; [|discriminate L].
 injection L as A D R; subst q lc ret.
 match goal with |- context[evaluate (_,?v)] => apply (@zero_linear F v n) end; [reflexivity|exact B].
Qed.
Lemma fp2_copy_cost : @Cost F installed (routine guestFn_fp2_copy) 97.
Proof.
 change (@Cost F installed (routine guestFn_fp2_copy) ((1+96)+0)).
 cbn [routine guestFn_fp2_copy body]. apply compose.
 - apply copy_call. reflexivity.
 - apply zero_cost; exact I.
Qed.
Lemma fp2_zero_cost : @Cost F installed (routine guestFn_fp2_set_zero) 97.
Proof.
 change (@Cost F installed (routine guestFn_fp2_set_zero) ((1+96)+0)).
 cbn [routine guestFn_fp2_set_zero body]. apply compose.
 - apply zero_call. reflexivity.
 - apply zero_cost; exact I.
Qed.
Lemma g2_copy_cost : @Cost F installed (routine guestFn_g2_copy) 289.
Proof.
 change (@Cost F installed (routine guestFn_g2_copy) ((1+288)+0)).
 cbn [routine guestFn_g2_copy body]. apply compose.
 - apply copy_call. reflexivity.
 - apply zero_cost; exact I.
Qed.
End Witness.
Print Assumptions g2_copy_cost.
