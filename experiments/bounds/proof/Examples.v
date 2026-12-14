From Galette Require Import Base.
From Candidate Require Import Flow Intervals Slice Tolls Accounting Rates NativeReserve Matrix.
From Candidate Require Import Revised0016 Revised0024 Revised0928 Revised0968 Revised1040 Revised1056 Revised1064.
Open Scope N_scope.
Definition ledger : entries :=
 ((rows0016++(rows0024++rows0928))++((rows0968++rows1040)++(rows1056++rows1064))).
Lemma ledger_valid : good ledger.
Proof. exact (merged _ _ (merged _ _ raised0016
 (merged _ _ raised0024
 raised0928))
 (merged _ _ (merged _ _ raised0968
 raised1040)
 (merged _ _ raised1056
 raised1064))). Qed.

Theorem run_attempt_repeat steps k :
 Run rates floorAt 974804 (region 974804 2620) steps (repeat (cut 975844 975796 1628) k) ->
 steps <= 315781549 + N.of_nat k * 8.
Proof.
 exact (use_single ledger 974804 2620 315781549 975844 975796 1628 8 k steps ledger_valid
  (eq_refl true <: containsRow ledger 974804 2620 315781549 = true)
  (eq_refl true <: valid ledger (cut 975844 975796 1628,8) = true)).
Qed.

Theorem execute_block_repeat steps k :
 Run rates floorAt 968200 (region 968200 6604) steps (repeat (cut 970540 970044 4760) k) ->
 steps <= 315615721 + N.of_nat k * 52940124.
Proof.
 exact (use_single ledger 968200 6604 315615721 970540 970044 4760 52940124 k steps ledger_valid
  (eq_refl true <: containsRow ledger 968200 6604 315615721 = true)
  (eq_refl true <: valid ledger (cut 970540 970044 4760,52940124) = true)).
Qed.

Theorem process_transaction_repeat steps k :
 Run rates floorAt 948836 (region 948836 15000) steps (repeat (cut 952620 952540 11296) k) ->
 steps <= 52892326 + N.of_nat k * 21.
Proof.
 exact (use_single ledger 948836 15000 52892326 952620 952540 11296 21 k steps ledger_valid
  (eq_refl true <: containsRow ledger 948836 15000 52892326 = true)
  (eq_refl true <: valid ledger (cut 952620 952540 11296,21) = true)).
Qed.

Theorem g2_mul_repeat steps k :
 Run rates floorAt 802160 (region 802160 1276) steps (repeat (cut 803140 802608 828) k) ->
 steps <= 641269 + N.of_nat k * 640743.
Proof.
 exact (use_single ledger 802160 1276 641269 803140 802608 828 640743 k steps ledger_valid
  (eq_refl true <: containsRow ledger 802160 1276 641269 = true)
  (eq_refl true <: valid ledger (cut 803140 802608 828,640743) = true)).
Qed.

Theorem bls_g2_msm_exec_repeat steps k :
 Run rates floorAt 875924 (region 875924 2240) steps (repeat (cut 877868 876492 1672) k) ->
 steps <= 1693800 + N.of_nat k * 1693187.
Proof.
 exact (use_single ledger 875924 2240 1693800 877868 876492 1672 1693187 k steps ledger_valid
  (eq_refl true <: containsRow ledger 875924 2240 1693800 = true)
  (eq_refl true <: valid ledger (cut 877868 876492 1672,1693187) = true)).
Qed.

Theorem memcpy_repeat steps k :
 Run rates floorAt 6312 (region 6312 336) steps (repeat (cut 6400 6336 312) k) ->
 steps <= 47 + N.of_nat k * 17.
Proof.
 exact (use_single ledger 6312 336 47 6400 6336 312 17 k steps ledger_valid
  (eq_refl true <: containsRow ledger 6312 336 47 = true)
  (eq_refl true <: valid ledger (cut 6400 6336 312,17) = true)).
Qed.

Theorem memzero_repeat steps k :
 Run rates floorAt 6648 (region 6648 288) steps (repeat (cut 6728 6668 268) k) ->
 steps <= 38 + N.of_nat k * 16.
Proof.
 exact (use_single ledger 6648 288 38 6728 6668 268 16 k steps ledger_valid
  (eq_refl true <: containsRow ledger 6648 288 38 = true)
  (eq_refl true <: valid ledger (cut 6728 6668 268,16) = true)).
Qed.
Print Assumptions g2_mul_repeat.
