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
From Candidate Require Import Loops Recursion.
From Candidate Require Import Progress Stride Gas.
From Candidate Require Import Bytes.
Lemma installed_zb : FLOOKUP installed (strlit "is_zero_bytes") = binding guestFn_is_zero_bytes.
Proof. exact (eq_refl (binding guestFn_is_zero_bytes) <:
  FLOOKUP installed (strlit "is_zero_bytes") = binding guestFn_is_zero_bytes). Qed.
Lemma installed_be : FLOOKUP installed (strlit "u256_from_be") = binding guestFn_u256_from_be.
Proof. exact (eq_refl (binding guestFn_u256_from_be) <:
  FLOOKUP installed (strlit "u256_from_be") = binding guestFn_u256_from_be). Qed.
Local Opaque installed enhanced.
Section ReadBytes.
Context {F : Type}.
Lemma deccall_preserves x y sh f xs p : x<>y ->
 @keeps F x p -> @keeps F x (DecCall y sh f xs p).
Proof.
 intros D A s r u E K. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 match type of E with context[match ?opt with _ => _ end] => destruct opt as [vs|] end;
 [|injection E as R U;subst;contradiction].
 destruct (lookup_code _ _ _) as [[q [lc ret]]|]; [|injection E as R U;subst;contradiction].
 destruct (clock s =? 0); [injection E as R U;subst;contradiction|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (q,_)) as [[v|] t]; [destruct v|];
 try (injection E as R U;subst;contradiction).
 destruct (_ && _)%bool; [|injection E as R U;subst;contradiction].
 destruct (evaluate (p,_)) as [z m] eqn:W. injection E as R U;subst r u.
 specialize (A _ _ _ W K). unfold same in A |- *.
 cbn [set_locals locals set_var] in A |- *.
 change (FLOOKUP (res_var (locals m) (y,FLOOKUP (locals s) y)) x = FLOOKUP (locals s) x).
 rewrite FLOOKUP_pan_res_var_thm. destruct (decide (x=y));[contradiction|].
 rewrite A,FLOOKUP_UPDATE. destruct (decide (y=x));congruence.
Qed.
Lemma return_preserves x e : @keeps F x (panLang.Return e).
Proof.
 intros s r u E K. rewrite evaluate_unfold in E; cbn [evaluate_body] in E.
 destruct (eval s e);[destruct (_ <=? _)|]; injection E as R U;subst;contradiction.
Qed.
Ltac local_kept :=
 repeat first [apply Frame.choose | apply Frame.declared; intro | apply deccall_preserves; [discriminate|]
 | apply Frame.sequence | apply return_preserves | apply preserves_ok; reflexivity].
Lemma read_word n : n < 2^63 ->
 @fixed F lim n installed (routine guestFn_u256_from_be) (4+n).
Proof.
 intro H. cbn [routine guestFn_u256_from_be body]. apply fixed_seq.
 - apply (charge_sound installed enhanced enhanced_sound).
   cbn [charge]. rewrite bswap. reflexivity.
 - local_kept.
 - do 4 (apply fixed_dec; [discriminate|]).
   replace n with (n*(1+0)+0) at 2 by lia.
   apply init_sequence; [discriminate|exact H|apply unsigned_less| | |].
   + repeat first [apply prog_dec; [discriminate|discriminate|]
     | apply prog_seq | apply prog_if | apply still_assign;[discriminate|discriminate|]
     | apply still_skip | apply next_index;discriminate].
     all: apply still_assign; discriminate.
   + apply (charge_sound installed enhanced enhanced_sound);reflexivity.
   + apply zero_cost;exact I.
Qed.
Lemma limited_call x sh f args p b c :
 (forall (s : state 64 F) vs q lc ret,
  code s = installed -> OPT_MMAP (eval s) args = Some vs ->
  lookup_code installed f vs = Some (q,(lc,ret)) ->
  clock (dec_clock s) <= b + clock (snd (evaluate (q,set_locals lc (dec_clock s))))) ->
 @Cost F installed p c -> @Cost F installed (DecCall x sh f args p) (1+b+c).
Proof.
 intros A H s E. rewrite evaluate_unfold; cbn [evaluate_body].
 destruct (OPT_MMAP _ _) as [vs|] eqn:G; [|cbn;lia].
 rewrite E. destruct (lookup_code _ _ _) as [[q [lc ret]]|] eqn:L; [|cbn;lia].
 destruct (clock s =? 0); [cbn [snd clock set_locals empty_locals]; lia|].
 specialize (A _ _ _ _ _ E G L). rewrite fix_clock_evaluate.
 destruct (evaluate (q,_)) as [v t] eqn:U.
 pose proof (same_code installed _ _ _ _ U E) as Hu.
 repeat match goal with
 | |- context[evaluate (p,?st)] => specialize (H st Hu); destruct (evaluate (p,st))
 | |- context[match ?z with _ => _ end] => destruct z
 end; cbn [snd clock empty_locals set_locals set_var dec_clock set_clock] in *; lia.
Qed.
Ltac literal bindingEq thm n :=
 apply limited_call;[|assumption];intros s vs q lc ret C G L;
 cbn [OPT_MMAP] in G; match type of G with context[eval s ?e] => destruct (eval s e) eqn:G1 end; [|discriminate G]; injection G as V; subst vs;
 unfold lookup_code in L; rewrite bindingEq in L;
 cbn [binding guestFn_is_zero_bytes guestFn_u256_from_be] in L;
 destruct (_ && _)%bool in L; [|discriminate L];
 injection L as A D R;subst q lc ret;
 match goal with |- context[evaluate (_,?st)] => exact (thm n ltac:(reflexivity) st C eq_refl) end.
Lemma test16 x sh e p c : @Cost F installed p c ->
 @Cost F installed (DecCall x sh (strlit "is_zero_bytes") [e;panLang.Const (n2w 16)] p) (1+16+c).
Proof. intro H. literal installed_zb (@zero_bytes F) 16. Qed.
Lemma read32 x sh e p c : @Cost F installed p c ->
 @Cost F installed (DecCall x sh (strlit "u256_from_be") [e;panLang.Const (n2w 32)] p) (1+(4+32)+c).
Proof. intro H. literal installed_be read_word 32. Qed.
End ReadBytes.
Print Assumptions read32.
