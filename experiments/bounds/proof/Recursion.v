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
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas.
Lemma copy_value : enhanced (strlit "g2_copy") = Some 289.
Proof. exact (eq_refl (Some 289) <: enhanced (strlit "g2_copy") = Some 289). Qed.
Local Opaque installed enhanced.
Section ScalarBody.
Context {F : Type}.
Lemma under_final x limit env p q a b :
 @Under F x limit env p a -> @Cost F env q b ->
 @Under F x limit env (Seq p q) (a+b).
Proof.
 intros Hp Hq s H T. specialize (Hp s H T).
 rewrite evaluate_unfold; cbn [evaluate_body]. rewrite fix_clock_evaluate.
 destruct (evaluate (p,s)) as [r u] eqn:E.
 specialize (Hq u (same_code env p s r u E H)).
 destruct r; cbn [snd] in *; lia.
Qed.
Lemma priced_loop limit :
 @Under F indexName limit installed scalarLoop (limit*9620).
Proof.
 intros s E T. destruct (open_prices _ g2prices) as (D&A&_).
 eapply N.le_trans; [exact (scalar_clock _ _ _ _ s enhanced_sound D A E)|].
 apply N.add_le_mono_r,N.mul_le_mono_r,T.
Qed.
Definition mulBudget limit := 396 + limit * 615680.
Theorem g2_mul_under limit :
 @Under F (strlit "n") limit installed (routine guestFn_g2_mul) (mulBudget limit).
Proof.
 destruct (open_prices _ g2prices) as (_&_&I&H&A&R).
 replace (mulBudget limit) with (1+0+(1+2+(101+(limit*64*9620+(290+(1+0)))))) by (unfold mulBudget;lia).
 cbn [routine guestFn_g2_mul body].
 eapply under_deccall; [discriminate|exact enhanced_sound|exact H|].
 eapply under_deccall; [discriminate|exact enhanced_sound|exact A|].
 apply under_seq.
 - exact (call_bound installed enhanced _ _ (Some (None,None)) _ enhanced_sound I Logic.I).
 - apply call_keeps.
 - apply under_scaled. apply under_dec; [discriminate|].
   apply under_final.
   + exact (priced_loop (limit*64)).
   + apply compose.
     * exact (call_bound installed enhanced _ _ (Some (None,None)) _ enhanced_sound copy_value Logic.I).
     * apply compose.
       -- exact (call_bound installed enhanced _ _ (Some (None,None)) _ enhanced_sound R Logic.I).
       -- apply zero_cost; exact Logic.I.
Qed.
End ScalarBody.
Print Assumptions g2_mul_under.
Lemma mul_binding : FLOOKUP installed (strlit "g2_mul") = binding guestFn_g2_mul.
Proof. exact (eq_refl (binding guestFn_g2_mul) <:
  FLOOKUP installed (strlit "g2_mul") = binding guestFn_g2_mul). Qed.
Theorem g2_literal {F} dst p k n :
 @Cost F installed
   (Call (Some (None,None)) (strlit "g2_mul") [dst;p;k;panLang.Const (n2w n)])
   (1+mulBudget n).
Proof.
 apply unit_call. intros s vs q lc ret C G L. cbn [OPT_MMAP] in G.
 destruct (eval s dst); [|discriminate G]. destruct (eval s p); [|discriminate G].
 destruct (eval s k); [|discriminate G]. injection G as V; subst vs.
 unfold lookup_code in L. rewrite mul_binding in L.
 cbn [binding guestFn_g2_mul] in L.
 destruct (_ && _)%bool in L; [|discriminate L].
 injection L as A D R; subst q lc ret.
 match goal with |- context[evaluate (_,?v)] => apply (@g2_mul_under F n v) end.
 - exact C.
 - change (w2n (n2w n : word 64) <= n). rewrite w2n_n2w. apply N.Div0.mod_le.
Qed.
Theorem g2_four {F} dst p k :
 @Cost F installed
   (Call (Some (None,None)) (strlit "g2_mul") [dst;p;k;panLang.Const (n2w 4)])
   2463117.
Proof. exact (g2_literal dst p k 4). Qed.
Theorem g2_ten {F} dst p k :
 @Cost F installed
   (Call (Some (None,None)) (strlit "g2_mul") [dst;p;k;panLang.Const (n2w 10)])
   6157197.
Proof. exact (g2_literal dst p k 10). Qed.
Print Assumptions g2_four.
