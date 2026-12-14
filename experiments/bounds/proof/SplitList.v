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
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import MotionProof BufferCost DynCost InferPrice PhaseTable ParseCost.
From Candidate Require Import LogicShell KeccakInit.
From Candidate Require Import MainCost PrefixCost ParseBreak.
From Candidate Require Import BeforeMain GenericCall.
From Candidate Require Import OffsetCheck InputGuard.
From Candidate Require Import OffsetCall FixedPass FixedTable.
From Galette.cakeml.semantics Require Import ast.
Import panLang.
From Candidate Require Import FlowCheck ReadLength.
Definition countName := strlit "count".
Definition firstName := strlit "first".
Definition quarter := panLang.Shift Lsr (Var Local firstName) (panLang.Const (n2w 2)) : exp 64.
Definition maxList := 1073741823.
Definition listTicks := 2147483652.
Lemma list_code : FLOOKUP installed (strlit "ssz_split_var_list")=binding guestFn_ssz_split_var_list.
Proof. exact (eq_refl (binding guestFn_ssz_split_var_list) <: FLOOKUP installed (strlit "ssz_split_var_list")=binding guestFn_ssz_split_var_list). Qed.
Local Opaque installed enhanced.
Section Split.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Lemma divide4 s w : has firstName w s -> w2n w<=4294967295 ->
 exists z, eval s quarter=Some (ValWord z) /\ w2n z<=maxList.
Proof.
 intros H B. unfold has in H. cbn [quarter eval]. rewrite H.
 exists (word_lsr w 2). split;[reflexivity|]. rewrite w2n_lsr. unfold maxList;lia.
Qed.
Lemma after_read p b a c d e : @holds F firstName 4294967295 p b ->
 @Cost F installed (Dec firstName One (pack a c d e) p) b.
Proof.
 intros A s C. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (eval s _) as [v|] eqn:E;[|cbn [snd];lia].
 destruct (packed _ _ _ _ _ _ E) as (w&->&L). destruct (bool_decide _);[|cbn [snd];lia].
 match goal with |- context[evaluate (p,?u)] =>
   specialize (A u w C eq_refl ltac:(lia)); destruct (evaluate (p,u))
 end. exact A.
Qed.
Lemma quartered p b : @holds F countName maxList p b ->
 @holds F firstName 4294967295 (Dec countName One quarter p) b.
Proof.
 intros A s w C H L. destruct (divide4 _ _ H L) as (z&D&Z).
 rewrite evaluate_unfold;cbn [evaluate_body]. rewrite D.
 destruct (bool_decide _);[|cbn [snd];lia].
 match goal with |- context[evaluate (p,?u)] =>
   specialize (A u z C eq_refl Z); destruct (evaluate (p,u))
 end. exact A.
Qed.
Lemma prev x n y sh e p b : x<>y -> ix<>y ->
 (forall s w, code s=installed -> has x w s -> w2n w<=n -> has ix (n2w 0) s ->
 clock s<=b+clock (snd (evaluate (p,s)))) ->
 forall s w, code s=installed -> has x w s -> w2n w<=n -> has ix (n2w 0) s ->
 clock s<=b+clock (snd (evaluate (Dec y sh e p,s))).
Proof.
 intros X Y A s w C H L V. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (eval s e) as [v|];[|cbn [snd];lia]. destruct (bool_decide _);[|cbn [snd];lia].
 specialize (A (set_var y v s) w C (fresh_scope x y w s v ltac:(congruence) H) L
  (fresh_scope ix y (n2w 0) s v ltac:(congruence) V)).
 unfold set_var in A. destruct (evaluate (p,_)); exact A.
Qed.
Ltac do_call env t f b S A s E :=
 rewrite evaluate_unfold; cbn [evaluate_body];
 match goal with |- context[match ?opt with _ => _ end] =>
   destruct opt as [args|]; [|cbn;lia];
   destruct (lookup_code (code s) f args) as [[p [loc ret]]|] eqn:G; [|cbn;lia];
   destruct (clock s =? 0) eqn:Z; [cbn [snd clock empty_locals set_locals];lia|];
   rewrite fix_clock_evaluate;
   let B := fresh "child" in
   pose proof (lookup_charge env t f b s args p loc ret S A E G) as B;
   destruct (evaluate (p,set_locals loc (dec_clock s))) as [res u] eqn:Er;
   cbn [snd] in B
 end.

Lemma hold_call x limit t f b y sh xs q c :
 x <> y -> @Sound F installed t -> t f = Some b ->
 @holds F x limit q c -> @holds F x limit (DecCall y sh f xs q) (1+b+c).
Proof.
 intros N S A H s w E T L. do_call installed t f b S A s E.
 match goal with Er : evaluate (?prog,?st) = (?r,?u) |- _ =>
   pose proof (same_code installed prog st r u Er E) as Hu
 end.
 repeat match goal with
 | |- context[evaluate (q,?st)] =>
   let K := fresh "keep" in
   assert (K : has x w st) by
    (unfold has; cbn [set_var set_locals locals]; rewrite FLOOKUP_UPDATE;
     destruct (decide (y=x)); [congruence|exact T]);
   specialize (H st w Hu K L); destruct (evaluate (q,st))
 | |- context[match ?z with _ => _ end] => destruct z
 end; cbn [snd clock empty_locals set_locals set_var] in *; lia.
Qed.
Theorem split_cost : @Cost F installed (routine guestFn_ssz_split_var_list) listTicks.
Proof.
 destruct (open_prices _ g2prices) as (_&_&_&_&A&_).
 change listTicks with (0+(1+(1+(1+(1+2+(maxList*(1+1)+0)))))).
 cbn [routine guestFn_ssz_split_var_list body].
 apply compose;[apply (charge_sound installed _ fail_sound);reflexivity|].
 apply compose;[apply (charge_sound installed _ fail_sound);reflexivity|].
 apply after_read. apply skip_before;[apply (charge_sound installed _ fail_sound);reflexivity|apply preserves_ok;reflexivity|].
 apply quartered. apply skip_before;[apply (charge_sound installed _ fail_sound);reflexivity|apply preserves_ok;reflexivity|].
 eapply hold_call;[discriminate|exact enhanced_sound|exact A|].
 apply initial_x;[discriminate|]. apply prev;[discriminate|discriminate|].
 apply many_checks;[reflexivity|reflexivity|reflexivity| |];apply (charge_sound installed _ fail_sound);reflexivity.
Qed.
End Split.
