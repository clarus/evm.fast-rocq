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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore DigitOut Limb PrimeCode QuadArithmetic QuadCompare QuadCall Carried AtZero DigitFlow Concludes CrossShift Yields.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Quad).
Lemma plus s x y : contains s da (repr x) -> contains s db (repr y) ->
 gives_back s (routine guestFn_u256_add_carry) (QuadCall.add x y).
Proof.
 intros A B. unfold contains,da in A;unfold contains,db in B.
 cbn [routine guestFn_u256_add_carry body].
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
 apply Yields.result;[localize;reflexivity|reflexivity].
Qed.

Ltac saturated fn U P :=
 unfold lookup_code;rewrite (proj1 P),U;cbn [binding fn];
 match goal with |- context[if ?test then _ else _] =>
   let H:=fresh "args_ok" in assert (H:test=true) by
   (apply Bool.andb_true_iff;split;[reflexivity|apply bool_decide_spec;repeat constructor]);
   rewrite H;reflexivity end.
Lemma summed s i j x y : proper s ->read s i (repr x) -> read s j (repr y) ->
 runs s (strlit "u256_add_carry") [i;j] (QuadCall.add x y).
Proof.
 intros P A B. exists [repr x;repr y],(routine guestFn_u256_add_carry).
 eexists;split.
 - unfold read in A,B;cbn [OPT_MMAP];rewrite A,B;reflexivity.
 - split;[saturated guestFn_u256_add_carry code_u256_add_carry P|apply plus;reflexivity].
Qed.
Definition half x := mk (across (l0 x) (l1 x)) (across (l1 x) (l2 x)) (across (l2 x) (l3 x)) (word_lsr (l3 x) 1).
Definition ceilHalf x w := mk (across (l0 x) (l1 x)) (across (l1 x) (l2 x)) (across (l2 x) (l3 x)) (across (l3 x) w).
Definition half_mod x y :=
 if w2n (l0 x) mod 2=?0 then half x else ceilHalf (Limb.result x y (W 0)) (flag x y (W 0)).
Definition arg := strlit "x".
Definition modulusName := strlit "m".
Lemma scaled s x y : proper s -> contains s arg (repr x) -> contains s modulusName (repr y) ->
 gives_back s (routine guestFn_mod_half) (repr (half_mod x y)).
Proof.
 intros P A B. cbn [routine guestFn_mod_half body]. unfold half_mod.
 eapply Yields.choose with (k:=(w2n (l0 x) mod 2=?0)).
 - apply (condition s (ref arg)). unfold contains in A;unfold gives;cbn [eval ref];rewrite A;reflexivity.
 - intros U;rewrite U. apply Yields.result;[|reflexivity].
   unfold contains,arg in A;cbn [eval OPT_MMAP];rewrite A;reflexivity.
 - intros U;rewrite U. eapply Yields.receive with (a:=QuadCall.add x y).
   + eapply (summed _ _ _ x y);[exact P|exact A|exact B].
   + reflexivity.
   + intros t. apply Yields.result;reflexivity.
Qed.
Lemma halve s i j x y : proper s ->read s i (repr x) ->read s j (repr y) ->
 runs s (strlit "mod_half") [i;j] (repr (half_mod x y)).
Proof.
 intros P A B. exists [repr x;repr y],(routine guestFn_mod_half).
 eexists;split.
 - unfold read in A,B;cbn [OPT_MMAP];rewrite A,B;reflexivity.
 - split;[saturated guestFn_mod_half code_mod_half P|apply scaled;[exact P|reflexivity|reflexivity]].
Qed.
