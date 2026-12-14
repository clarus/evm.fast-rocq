(** Arithmetic only. No imports from the challenge and no certificate.
    All semantic, control-flow and gas premises are explicit hypotheses.
    Counts are represented by integers to avoid truncated subtraction. *)
From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.

(** The two return paths of bls_fp_mul. Each calls mul64x64 72 times
    and bls_fp_sub_raw once. Costs here are inclusive for the parent. *)
Lemma field_path_interval (short long F B : Z) :
  0 <= short -> 0 <= long ->
  F = short + long ->
  B = 3938 * short + 3943 * long + 61 * (72 * F) + 46 * F ->
  8376 * F <= B <= 8381 * F.
Proof. lia. Qed.

(** For the repeated-point tests with all-one scalars and at least two
    pairs per call. N counts pairs, C counts successful G2 MSM calls.
    D counts all doublings, G counts general additions, E counts additions
    taking the equal-x branch. E excludes the cost of nested doublings,
    already in D. These hypotheses must be justified separately. *)
Lemma repeated_point_count (N C D G E F : Z) :
  D = 509 * N + C ->
  G = 388 * N - 2 * C ->
  E = N + C ->
  F = 29 * D + 40 * G + 12 * E + 11 * N + 15 * C ->
  F = 30304 * N - 24 * C.
Proof. lia. Qed.

(** A different accounting for an envelope. Here D counts doublings
    called directly from the two scalar loops. Each addition is charged
    at most 41 field products, including any nested doubling. *)
Lemma g2_field_envelope (N C D A F : Z) :
  D <= 509 * N ->
  A <= 391 * N - C ->
  F <= 29 * D + 41 * A + 11 * N + 15 * C ->
  F <= 30803 * N - 26 * C.
Proof. lia. Qed.

(** Deliberately conditional gross gas budget for the selected workloads.
    B counts just the field-product part of the target trace.
    R also needs an independent bound to obtain a whole-block bound. *)
Lemma conditional_budget (N C F B R T : Z) :
  0 <= C ->
  11790 * N <= 200000000 + 6 * 30000000 ->
  F <= 30803 * N - 26 * C ->
  B <= 8381 * F ->
  T = R + B ->
  N <= 32230 /\ T <= R + 8320494962890.
Proof. lia. Qed.
