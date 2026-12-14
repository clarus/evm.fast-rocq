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
From Candidate Require Import Bytes Literals.
Definition restDecoder :=
 match routine guestFn_bls_fp_decode64 with DecCall _ _ _ _ p => p | _ => Skip end.
Lemma tail_decode : charge enhanced restDecoder = Some 77.
Proof. exact (eq_refl (Some 77) <: charge enhanced restDecoder = Some 77). Qed.
Lemma installed_decoder : FLOOKUP installed (strlit "bls_fp_decode64") = binding guestFn_bls_fp_decode64.
Proof. exact (eq_refl (binding guestFn_bls_fp_decode64) <:
  FLOOKUP installed (strlit "bls_fp_decode64") = binding guestFn_bls_fp_decode64). Qed.
Lemma installed_group : FLOOKUP installed (strlit "g2_subgroup_check") = binding guestFn_g2_subgroup_check.
Proof. exact (eq_refl (binding guestFn_g2_subgroup_check) <:
  FLOOKUP installed (strlit "g2_subgroup_check") = binding guestFn_g2_subgroup_check). Qed.
Lemma inf_value : enhanced (strlit "g2_is_inf") = Some 1.
Proof. exact (eq_refl (Some 1) <: enhanced (strlit "g2_is_inf") = Some 1). Qed.
Definition groupTable := put (extend installed
 (put enhanced (strlit "bls_fp_decode64") 94) (strlit "g2_decode")) (strlit "g2_subgroup_check") 2463124.
Lemma decode_price : groupTable (strlit "g2_decode") = Some 1054.
Proof. exact (eq_refl (Some 1054) <: groupTable (strlit "g2_decode") = Some 1054). Qed.
Lemma subgroup_value : groupTable (strlit "g2_subgroup_check") = Some 2463124.
Proof. reflexivity. Qed.
Local Opaque installed enhanced.
Theorem decoder_fixed {F} : @Cost F installed (routine guestFn_bls_fp_decode64) 94.
Proof.
 change (@Cost F installed (routine guestFn_bls_fp_decode64) (1+16+77)).
 cbn [routine guestFn_bls_fp_decode64 body]. apply test16.
 exact (charge_sound installed enhanced enhanced_sound restDecoder 77 tail_decode).
Qed.
Theorem subgroup_price {F} : @Cost F installed (routine guestFn_g2_subgroup_check) 2463124.
Proof.
 destruct (open_prices _ g2prices) as (_&_&_&H&A&R).
 change (@Cost F installed (routine guestFn_g2_subgroup_check)
   (1+0+(1+2+(2463117+(1+1+(1+0+0)))))).
 cbn [routine guestFn_g2_subgroup_check body].
 eapply dec_call_bound; [exact enhanced_sound|exact H|].
 eapply dec_call_bound; [exact enhanced_sound|exact A|].
 apply compose; [apply g2_four|].
 eapply dec_call_bound; [exact enhanced_sound|exact inf_value|].
 apply compose; [eapply call_bound; [exact enhanced_sound|exact R|exact I]|apply zero_cost; exact I].
Qed.
Theorem group_sound {F} : @Sound F installed groupTable.
Proof.
 refine (put_sound _ _ _ _ _ installed_group subgroup_price).
 apply extend_sound. exact (put_sound _ _ _ _ enhanced_sound installed_decoder decoder_fixed).
Qed.
