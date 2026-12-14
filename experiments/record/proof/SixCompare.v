From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words alignment.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From InitE.Guest Require Import Ast HostMemory GasLimit.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Guest CertificateTable Events Body Guard Witness Scalar Counter Frame Caps.
From Candidate Require Import Loops Motion MotionProof ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import Tight.
Open Scope hol_string_scope.
Open Scope N_scope.
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore Limb PrimeCode QuadArithmetic QuadCompare Carried AtZero DigitFlow Concludes CrossShift Yields FiniteWalk Stuck Euclid Falls Halving InversionLoop BlsCode SixLimbs.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Six).
Definition less x y := bit (value x<?value y).
Ltac answer x y :=
 eapply Contract.done;[apply WordData.lit_ok|unfold exact_value,less];
 first [rewrite (proj2 (N.ltb_lt (value x) (value y))) by (unfold value,Limb.base;lia);reflexivity
       |rewrite (proj2 (N.ltb_ge (value x) (value y))) by (unfold value,Limb.base;lia);reflexivity].
Ltac finish_comparison x y aa bb A B :=
 let V:=fresh "L" in let W:=fresh "U" in
 eapply Contract.cases;
 [eapply lt with (a:=aa) (b:=bb);[unfold gives;cbn [eval];rewrite A;reflexivity|unfold gives;cbn [eval];rewrite B;reflexivity]
 |intros V;apply N.ltb_lt in V;answer x y
 |intros W;apply N.ltb_ge in W;answer x y].
Ltac check_digit x y aa bb A B :=
 let U:=fresh "D" in let V:=fresh "S" in
 eapply Contract.cases;
 [eapply neq with (a:=aa) (b:=bb);[unfold gives;cbn [eval];rewrite A;reflexivity|unfold gives;cbn [eval];rewrite B;reflexivity]
 |intros U;apply Bool.negb_true_iff,N.eqb_neq in U;finish_comparison x y aa bb A B
 |intros V;apply Bool.negb_false_iff,N.eqb_eq in V].
Lemma cmp s x y : contains s da (repr x) -> contains s db (repr y) ->
 cert s (routine guestFn_bls_fp_lt_raw) 0 (fun _=>True) (exact_value (V (less x y))).
Proof.
 intros A B. unfold contains,da in A;unfold contains,db in B.
 pose proof (word_span (l0 x));pose proof (word_span (l1 x));pose proof (word_span (l2 x)).
 pose proof (word_span (l0 y));pose proof (word_span (l1 y));pose proof (word_span (l2 y)).
 pose proof (word_span (l3 x));pose proof (word_span (l4 x)).
 pose proof (word_span (l3 y));pose proof (word_span (l4 y)).
 cbn [routine guestFn_bls_fp_lt_raw body].
 check_digit x y (l5 x) (l5 y) A B.
 check_digit x y (l4 x) (l4 y) A B.
 check_digit x y (l3 x) (l3 y) A B.
 check_digit x y (l2 x) (l2 y) A B.
 check_digit x y (l1 x) (l1 y) A B.
 finish_comparison x y (l0 x) (l0 y) A B.
Qed.
