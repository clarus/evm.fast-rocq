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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore DigitOut Limb PrimeCode QuadArithmetic QuadCompare.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Quad).
Definition binary (op:Quad->Quad->v 64) s i j : Result :=
 fun v _=>exists x y,read s i (repr x) /\ read s j (repr y) /\ v=op x y.
Lemma binary_ok f p sh op :
 FLOOKUP installed f=Some ([(da,components);(db,components)],(p,sh)) ->
 (forall s x y,contains s da (repr x) -> contains s db (repr y) ->
   cert s p 0 (fun _=>True) (exact_value (op x y))) ->
 forall s i j, proper s -> target s f [i;j] 0 (binary op s i j).
Proof.
 intros U D s i j P;apply target_ok;[exact P|].
 intros args q loc ret E L. cbn [OPT_MMAP] in E.
 destruct (eval s i) as [a|] eqn:H;[|discriminate E].
 destruct (eval s j) as [b|] eqn:G;[|discriminate E].
 injection E as E;subst args. unfold lookup_code in L;rewrite U in L.
 destruct (_ && _)%bool eqn:B in L;[|discriminate L].
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M.
 assert (W:shape_of a=components /\ shape_of b=components).
 { repeat match goal with J : list.LIST_REL _ (_::_) _ |- _ => inversion J;clear J;subst end;cbn [snd] in *;split;congruence. }
 destruct (four_shape _ (proj1 W)) as (a0&a1&a2&a3&->),(four_shape _ (proj2 W)) as (b0&b1&b2&b3&->).
 injection L as Q T Y;subst.
 set (x:=mk a0 a1 a2 a3);set (y:=mk b0 b1 b2 b3).
 eapply refine_result;[eapply (D _ x y);reflexivity|auto|].
 intros v t ->. exists x,y;split;[exact H|split;[exact G|reflexivity]].
Qed.
Definition add x y := five (Limb.result x y (W 0)) (flag x y (W 0)).
Definition sub x y := repr (difference x y).
Definition compare x y := V (less x y).
Lemma carried s i j : proper s -> target s (strlit "u256_add_carry") [i;j] 0 (binary add s i j).
Proof. apply (binary_ok _ (routine guestFn_u256_add_carry) (Comb [One;One;One;One;One]));[exact code_u256_add_carry|exact QuadArithmetic.plus]. Qed.
Lemma minus s i j : proper s -> target s (strlit "u256_sub") [i;j] 0 (binary sub s i j).
Proof. apply (binary_ok _ (routine guestFn_u256_sub) components);[exact code_u256_sub|exact QuadArithmetic.minus]. Qed.
Lemma smaller s i j : proper s -> target s (strlit "u256_lt") [i;j] 0 (binary compare s i j).
Proof. apply (binary_ok _ (routine guestFn_u256_lt) One);[exact code_u256_lt|exact QuadCompare.cmp]. Qed.
Lemma same x y : repr x=repr y -> x=y.
Proof. destruct x,y;intros E;injection E as A B C D;subst;reflexivity. Qed.
Lemma unique s i x y : read s i (repr x) -> read s i (repr y) -> x=y.
Proof. unfold read;intros A B;apply same;congruence. Qed.
