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
Definition fail_table := put blank (strlit "ssz_fail") 0.
Lemma fail_installed : FLOOKUP installed (strlit "ssz_fail")=binding guestFn_ssz_fail.
Proof. exact (eq_refl (binding guestFn_ssz_fail) <: FLOOKUP installed (strlit "ssz_fail")=binding guestFn_ssz_fail). Qed.
Lemma offset_installed : FLOOKUP installed (strlit "ssz_check_offsets")=binding guestFn_ssz_check_offsets.
Proof. exact (eq_refl (binding guestFn_ssz_check_offsets) <: FLOOKUP installed (strlit "ssz_check_offsets")=binding guestFn_ssz_check_offsets). Qed.
Local Opaque installed.
Section Price.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Lemma fail_sound : @Sound F installed fail_table.
Proof. refine (put_sound _ _ _ _ b_sound fail_installed _). apply (charge_sound installed _ b_sound);reflexivity. Qed.
Definition test_x x := Cmp Less (Var Local ix) (Var Local x) : exp 64.
Lemma initial_x x n sh p b :
 x<>ix -> (forall s w, code s=installed -> has x w s -> w2n w<=n -> has ix (n2w 0) s ->
 clock s<=b+clock (snd (evaluate (p,s)))) ->
 @holds F x n (Dec ix sh (panLang.Const (n2w 0)) p) b.
Proof.
 intros D A s w C H L. rewrite evaluate_unfold;cbn [evaluate_body eval].
 destruct (bool_decide _);[|cbn [snd];lia].
 match goal with |- context[evaluate (p,?u)] =>
   assert (I : has x w u) by (unfold has;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;
    destruct (decide (ix=x));[congruence|exact H]);
   specialize (A u w C I L eq_refl); destruct (evaluate (p,u))
 end. exact A.
Qed.
Lemma many_checks x n p q a b :
 n<2^63 -> motion unitUp ix p=Some true -> motion unitUp x p=Some false ->
 @Cost F installed p a -> @Cost F installed q b ->
 forall s w, code s=installed -> has x w s -> w2n w<=n -> has ix (n2w 0) s ->
 clock s<=n*(1+a)+b+clock (snd (evaluate (Seq (While (test_x x) p) q,s))).
Proof.
 intros N U D P Q s w C H L I.
 assert (G : counts (test_x x) p s=Some (w2n w)).
 { unfold counts. unfold test_x,plan,Credits.choose,steps;cbn beta iota. rewrite U.
   cbn [credit];unfold end_index,fixed;cbn beta iota. rewrite D.
   unfold value,has in *. cbn [eval]. rewrite H,I. cbn [ValWord].
   change (Some (index true w-9223372036854775808)=Some (w2n w)).
   unfold index. rewrite (proj2 (N.leb_gt _ _)) by (change (2^63) with 9223372036854775808 in N;lia).
   f_equal;lia. }
 pose proof (counted _ _ _ _ _ counting P s _ C G) as B.
 rewrite evaluate_unfold;cbn [evaluate_body]. rewrite fix_clock_evaluate.
 destruct (evaluate (While _ _,s)) as [[r|] t] eqn:E;cbn [snd] in B.
 - cbn [snd];nia.
 - specialize (Q t (same_code _ _ _ _ _ E C));nia.
Qed.
Lemma offsets n : n<2^63 -> @holds F lim n (routine guestFn_ssz_check_offsets) (n*(1+2)+1).
Proof.
 intros N. cbn [routine guestFn_ssz_check_offsets body].
 rewrite <- (N.add_0_l (n*(1+2)+1)). apply skip_before.
 - apply (charge_sound installed _ fail_sound);reflexivity.
 - apply Frame.choose;[|apply preserves_ok;reflexivity].
   intros s r u E K. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s _) as [v|];[destruct (_ <=? _)|]; injection E as E B;subst;contradiction.
 - apply initial_x;[discriminate|]. apply many_checks;[assumption|reflexivity|reflexivity| |];
   apply (charge_sound installed _ fail_sound);reflexivity.
Qed.
End Price.
