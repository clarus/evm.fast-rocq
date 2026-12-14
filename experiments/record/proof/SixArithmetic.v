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
Definition seven x w := panSem.RStruct [V (l0 x);V (l1 x);V (l2 x);V (l3 x);V (l4 x);V (l5 x);V w].
Definition sub x y := seven (difference x y) (flag x (SixLimbs.neg y) (W 1)).
Definition add x y := seven (SixLimbs.result x y (W 0)) (flag x y (W 0)).
Lemma minus s x y : contains s da (repr x) -> contains s db (repr y) ->
 cert s (routine guestFn_bls_fp_sub_raw) 0 (fun _=>True) (exact_value (sub x y)).
Proof.
 intros A B. unfold contains,da in A;unfold contains,db in B.
 cbn [routine guestFn_bls_fp_sub_raw body].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply QuadArithmetic.primitive with (a:=l0 x) (b:=l0 (SixLimbs.neg y)) (c:=(W 1));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply QuadArithmetic.primitive with (a:=l1 x) (b:=l1 (SixLimbs.neg y)) (c:=snd (o0 x (SixLimbs.neg y) (W 1)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply QuadArithmetic.primitive with (a:=l2 x) (b:=l2 (SixLimbs.neg y)) (c:=snd (o1 x (SixLimbs.neg y) (W 1)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply QuadArithmetic.primitive with (a:=l3 x) (b:=l3 (SixLimbs.neg y)) (c:=snd (o2 x (SixLimbs.neg y) (W 1)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply QuadArithmetic.primitive with (a:=l4 x) (b:=l4 (SixLimbs.neg y)) (c:=snd (o3 x (SixLimbs.neg y) (W 1)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply QuadArithmetic.primitive with (a:=l5 x) (b:=l5 (SixLimbs.neg y)) (c:=snd (o4 x (SixLimbs.neg y) (W 1)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply Contract.done;[localize;reflexivity|reflexivity].
Qed.
