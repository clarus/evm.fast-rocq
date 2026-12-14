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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore Limb PrimeCode QuadArithmetic QuadCompare Carried AtZero DigitFlow Concludes CrossShift Yields FiniteWalk Stuck Euclid Falls Halving InversionLoop BlsCode SixLimbs SixArithmetic.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Six).
Lemma plus s x y : contains s da (repr x) -> contains s db (repr y) ->
 gives_back s (routine guestFn_bls_fp_add_raw) (SixArithmetic.add x y).
Proof.
 intros A B. unfold contains,da in A;unfold contains,db in B.
 cbn [routine guestFn_bls_fp_add_raw body].
 eapply Yields.declare with (a:=pair);[reflexivity|reflexivity|].
 eapply Yields.primitive with (a:=l0 x) (b:=l0 y) (c:=(W 0));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|unfold is_valid_value,lookup_kvar;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);[apply bool_decide_spec;reflexivity|congruence]|].
 eapply Yields.declare with (a:=pair);[reflexivity|reflexivity|].
 eapply Yields.primitive with (a:=l1 x) (b:=l1 y) (c:=snd (o0 x y (W 0)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|unfold is_valid_value,lookup_kvar;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);[apply bool_decide_spec;reflexivity|congruence]|].
 eapply Yields.declare with (a:=pair);[reflexivity|reflexivity|].
 eapply Yields.primitive with (a:=l2 x) (b:=l2 y) (c:=snd (o1 x y (W 0)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|unfold is_valid_value,lookup_kvar;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);[apply bool_decide_spec;reflexivity|congruence]|].
 eapply Yields.declare with (a:=pair);[reflexivity|reflexivity|].
 eapply Yields.primitive with (a:=l3 x) (b:=l3 y) (c:=snd (o2 x y (W 0)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|unfold is_valid_value,lookup_kvar;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);[apply bool_decide_spec;reflexivity|congruence]|].
 eapply Yields.declare with (a:=pair);[reflexivity|reflexivity|].
 eapply Yields.primitive with (a:=l4 x) (b:=l4 y) (c:=snd (o3 x y (W 0)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|unfold is_valid_value,lookup_kvar;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);[apply bool_decide_spec;reflexivity|congruence]|].
 eapply Yields.declare with (a:=pair);[reflexivity|reflexivity|].
 eapply Yields.primitive with (a:=l5 x) (b:=l5 y) (c:=snd (o4 x y (W 0)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|unfold is_valid_value,lookup_kvar;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);[apply bool_decide_spec;reflexivity|congruence]|].
 apply Yields.result;[localize;reflexivity|reflexivity].
Qed.

Ltac saturated fn U P :=
 unfold lookup_code;rewrite (proj1 P),U;cbn [binding fn];
 match goal with |- context[if ?test then _ else _] =>
   let H:=fresh "args_ok" in assert (H:test=true) by
   (apply Bool.andb_true_iff;split;[reflexivity|apply bool_decide_spec;repeat constructor]);
   rewrite H;reflexivity end.
Lemma summed s i j x y : proper s ->read s i (repr x) -> read s j (repr y) ->
 runs s (strlit "bls_fp_add_raw") [i;j] (SixArithmetic.add x y).
Proof.
 intros P A B. exists [repr x;repr y],(routine guestFn_bls_fp_add_raw).
 eexists;split.
 - unfold read in A,B;cbn [OPT_MMAP];rewrite A,B;reflexivity.
 - split;[saturated guestFn_bls_fp_add_raw code_bls_fp_add_raw P|apply plus;reflexivity].
Qed.
Definition half x := mk (across (l0 x) (l1 x)) (across (l1 x) (l2 x)) (across (l2 x) (l3 x)) (across (l3 x) (l4 x)) (across (l4 x) (l5 x)) (word_lsr (l5 x) 1).
Definition ceilHalf x w := mk (across (l0 x) (l1 x)) (across (l1 x) (l2 x)) (across (l2 x) (l3 x)) (across (l3 x) (l4 x)) (across (l4 x) (l5 x)) (across (l5 x) w).
Definition arg:=strlit "x".
Definition prime:=mk (W 13402431016077863595) (W 2210141511517208575) (W 7435674573564081700)
 (W 7239337960414712511) (W 5412103778470702295) (W 1873798617647539866).
Definition half_mod x := if w2n (l0 x) mod 2=?0 then half x
 else ceilHalf (SixLimbs.result x prime (W 0)) (flag x prime (W 0)).
Lemma shift s i x : proper s->read s i (repr x) ->
 runs s (strlit "bls_fp_shr1") [i] (repr (half x)).
Proof.
 intros P A. exists [repr x],(routine guestFn_bls_fp_shr1). eexists. split.
 - unfold read in A;cbn [OPT_MMAP];rewrite A;reflexivity.
 - split;[saturated guestFn_bls_fp_shr1 code_bls_fp_shr1 P|].
   cbn [routine guestFn_bls_fp_shr1 body]. apply Yields.result;reflexivity.
Qed.
Lemma scaled s x : proper s->contains s arg (repr x)->
 gives_back s (routine guestFn_bls_fp_half_can) (repr (half_mod x)).
Proof.
 intros P A. cbn [routine guestFn_bls_fp_half_can body]. unfold half_mod.
 eapply Yields.choose with (k:=(w2n (l0 x) mod 2=?0)).
 - apply (condition s (ref arg)). unfold contains in A;unfold gives;cbn [eval ref];rewrite A;reflexivity.
 - intros U;rewrite U. apply Yields.tail. apply shift;[exact P|exact A].
 - intros U;rewrite U. eapply Yields.receive with (a:=SixArithmetic.add x prime).
   + eapply (summed _ _ _ x prime);[exact P|exact A|reflexivity].
   + reflexivity.
   + intros t. apply Yields.result;reflexivity.
Qed.
Lemma halve s i x : proper s->read s i (repr x)->
 runs s (strlit "bls_fp_half_can") [i] (repr (half_mod x)).
Proof.
 intros P A. exists [repr x],(routine guestFn_bls_fp_half_can). eexists. split.
 - unfold read in A;cbn [OPT_MMAP];rewrite A;reflexivity.
 - split;[saturated guestFn_bls_fp_half_can code_bls_fp_half_can P|apply scaled;[exact P|reflexivity]].
Qed.
