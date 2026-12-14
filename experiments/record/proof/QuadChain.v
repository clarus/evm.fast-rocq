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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore DigitOut Limb PrimeCode QuadArithmetic QuadCompare QuadCall Carried AtZero DigitFlow Concludes CrossShift Yields FiniteWalk Stuck Euclid Falls Halving InversionLoop QuadYield QuadShift QuadZero.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Quad) (i j k:varname).
Lemma consistent i s t : Frame.same i s t -> peek i t=peek i s.
Proof. unfold Frame.same,peek;intros H;rewrite H;reflexivity. Qed.
Theorem steps i j k : i<>j -> i<>k -> j<>k -> i<>modulusName -> j<>modulusName ->
 chain 256 (guard i) (inside i j) (peek i) (peek k).
Proof.
 intros D U V F M. constructor.
 - unfold inside;Falls.derive.
 - intros s n A. destruct (has_key _ _ _ A) as [x [_ ->]];apply bounds.
 - intros s n A L. destruct (has_key _ _ _ A) as [x [X ->]].
   pose proof (QuadShift.test _ _ _ X) as T. unfold Contract.test in T.
   destruct (value x mod 2=?0) eqn:B;[rewrite L in T;discriminate T|apply N.eqb_neq in B;lia].
 - intros s t P E. destruct (AtZero.join _ _ _ _ E) as [u [A B]].
   destruct (initial _ _ _ A) as [x [X ->]]. exists (value x);split;[exact (found s i x X)|].
   set (m:=set_var i (repr (half x)) (dec_clock s)) in *.
   assert (Y:at_key t i (half x)).
   { unfold at_key,contains. rewrite (Carried.local_keep _ _ _ _ (not_eq_sym D) m t B).
     exact (Stuck.set i (dec_clock s) (dec_clock s) _). }
   split;[rewrite (found _ _ _ Y),numeric;reflexivity|]. split.
   + apply consistent. exact (eq_trans (Carried.local_keep _ _ _ _ V m t B)
       (Carried.other k i (repr (half x)) (dec_clock s) U)).
   + intros Z. apply (QuadZero.forever _ _ D F M _ (proper_end _ _ _ _ E P)).
     split;[rewrite (found _ _ _ Y),numeric,Z;reflexivity|].
     exact (proj2 (QuadZero.finished m t None j M P (typed_call m t j P B) B ltac:(discriminate))).
Qed.
