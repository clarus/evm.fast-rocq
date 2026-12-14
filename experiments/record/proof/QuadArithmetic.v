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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore DigitOut Limb PrimeCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Quad).
Definition five x w := panSem.RStruct [V (l0 x);V (l1 x);V (l2 x);V (l3 x);V w].
Definition pack a b c := panSem.RStruct [V (fst (Limb.add a b c)); V (snd (Limb.add a b c))].
Lemma primitive s n i j k a b c p h (Q:Next) (R:Result) :
 gives s i a -> gives s j b -> gives s k c ->
 cert (set_var n (pack a b c) s) p h Q R ->
 cert s (Seq (Primitive n AddCarry [i;j;k]) p) h Q R.
Proof.
 intros A B C D r t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body OPT_MMAP] in E.
 unfold gives in A,B,C;rewrite A,B,C in E.
 set (v0:=pack a b c).
 change ((let '(r0,u):=if is_valid_value s Local n v0 then (None,set_var n v0 s) else (Some panSem.Error,s) in match r0 with None=>evaluate (p,u)|_=> (r0,u) end)=(r,t)) in E.
 destruct (is_valid_value _ _ _ _);[exact (D _ _ E)|injection E as U V;subst;split;[lia|exact I]].
Qed.
Lemma plus s x y : contains s da (repr x) -> contains s db (repr y) ->
 cert s (routine guestFn_u256_add_carry) 0 (fun _=>True) (exact_value (five (Limb.result x y (W 0)) (flag x y (W 0)))).
Proof.
 intros A B. unfold contains,da in A;unfold contains,db in B.
 cbn [routine guestFn_u256_add_carry body].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply primitive with (a:=l0 x) (b:=l0 y) (c:=(W 0));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply primitive with (a:=l1 x) (b:=l1 y) (c:=snd (o0 x y (W 0)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply primitive with (a:=l2 x) (b:=l2 y) (c:=snd (o1 x y (W 0)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply primitive with (a:=l3 x) (b:=l3 y) (c:=snd (o2 x y (W 0)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply Contract.done;[localize;reflexivity|reflexivity].
Qed.
Lemma minus s x y : contains s da (repr x) -> contains s db (repr y) ->
 cert s (routine guestFn_u256_sub) 0 (fun _=>True) (exact_value (repr (difference x y))).
Proof.
 intros A B. unfold contains,da in A;unfold contains,db in B.
 cbn [routine guestFn_u256_sub body].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply primitive with (a:=l0 x) (b:=l0 (Limb.neg y)) (c:=(W 1));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply primitive with (a:=l1 x) (b:=l1 (Limb.neg y)) (c:=snd (o0 x (Limb.neg y) (W 1)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply primitive with (a:=l2 x) (b:=l2 (Limb.neg y)) (c:=snd (o1 x (Limb.neg y) (W 1)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply let_in with (a:=pair);[reflexivity|].
 eapply primitive with (a:=l3 x) (b:=l3 (Limb.neg y)) (c:=snd (o2 x (Limb.neg y) (W 1)));
 [unfold gives;localize;rewrite A;reflexivity|unfold gives;localize;rewrite B;reflexivity|unfold gives;localize;reflexivity|].
 eapply Contract.done;[localize;reflexivity|reflexivity].
Qed.
