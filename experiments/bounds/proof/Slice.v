(** Source offsets are bytes from nativePc. Cost is in RISC-V steps. *)
From Galette Require Import Base.
From InitE.Baseline Require Import Artifacts.
From Candidate Require Import Flow Intervals.
Open Scope N_scope.

Definition region (pc size : N) :=
 classify (firstn (N.to_nat size) (skipn (N.to_nat pc) nativeCode)).
Definition work (t : Bounds) (pc bytes : N) := upper t pc (region pc bytes).

Lemma mul_price : work empty 12320 244 = 61.
Proof. exact (eq_refl 61 <: work empty 12320 244 = 61). Qed.
Lemma sub_price : work empty 702872 184 = 46.
Proof. exact (eq_refl 46 <: work empty 702872 184 = 46). Qed.
Lemma sha_price : work empty 53120 29904 = 7474.
Proof. exact (eq_refl 7474 <: work empty 53120 29904 = 7474). Qed.

Definition field_calls : External := fun dst n =>
 (dst = 12320 /\ Returns noChild 12320 (region 12320 244) n) \/
 (dst = 702872 /\ Returns noChild 702872 (region 702872 184) n).
Definition field_table : Bounds := fun dst =>
 if dst =? 12320 then Some 61 else if dst =? 702872 then Some 46 else None.
Theorem field_dominates : dominates field_calls field_table.
Proof.
 intros dst n [[-> H]|[-> H]].
 - exists 61. split; [reflexivity|]. rewrite <- mul_price.
   exact (returns_bound _ _ empty_sound _ _ _ H).
 - exists 46. split; [reflexivity|]. rewrite <- sub_price.
   exact (returns_bound _ _ empty_sound _ _ _ H).
Qed.
Lemma field_price : work field_table 704604 18120 = 8381.
Proof. exact (eq_refl 8381 <: work field_table 704604 18120 = 8381). Qed.
Theorem field_upper n :
 Returns field_calls 704604 (region 704604 18120) n -> n <= 8381.
Proof.
 intro H. rewrite <- field_price. exact (returns_bound _ _ field_dominates _ _ _ H).
Qed.
Theorem sha_upper n :
 Returns noChild 53120 (region 53120 29904) n -> n <= 7474.
Proof.
 intro H. rewrite <- sha_price. exact (returns_bound _ _ empty_sound _ _ _ H).
Qed.
Print Assumptions field_upper.
