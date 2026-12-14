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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore Limb PrimeCode QuadArithmetic QuadCompare Carried AtZero DigitFlow Concludes CrossShift Yields FiniteWalk Stuck Euclid Falls Halving InversionLoop BlsCode SixLimbs SixCompare SixArithmetic.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Six).
Definition binary (op:Six->Six->v 64) s i j : Result :=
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
 destruct (typed _ (proj1 W)) as [x ->],(typed _ (proj2 W)) as [y ->].
 injection L as Q T Y;subst.
 eapply refine_result;[eapply (D _ x y);reflexivity|auto|].
 intros v t ->. exists x,y;split;[exact H|split;[exact G|reflexivity]].
Qed.
Definition compare x y := V (less x y).
Lemma minus s i j : proper s -> target s (strlit "bls_fp_sub_raw") [i;j] 0 (binary sub s i j).
Proof. apply (binary_ok _ (routine guestFn_bls_fp_sub_raw) extended);[exact code_bls_fp_sub_raw|exact SixArithmetic.minus]. Qed.
Lemma smaller s i j : proper s -> target s (strlit "bls_fp_lt_raw") [i;j] 0 (binary compare s i j).
Proof. apply (binary_ok _ (routine guestFn_bls_fp_lt_raw) One);[exact code_bls_fp_lt_raw|exact SixCompare.cmp]. Qed.
Lemma same x y : repr x=repr y -> x=y.
Proof. destruct x,y;intros E;injection E as A B C D F G;subst;reflexivity. Qed.
Lemma unique s i x y : read s i (repr x) -> read s i (repr y) -> x=y.
Proof. unfold read;intros A B;apply same;congruence. Qed.
