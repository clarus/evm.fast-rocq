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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore Limb PrimeCode QuadArithmetic QuadCompare Carried AtZero DigitFlow Concludes CrossShift Yields FiniteWalk Stuck Euclid Falls Halving InversionLoop BlsCode SixLimbs SixCompare SixArithmetic SixCall SixYield SixShift.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Six) (i j k:varname).
Definition blocked i j s := peek i s=Some 0 /\ exists y,at_key s j y.
Lemma forever i j : i<>j ->forall s,proper s->blocked i j s -> ~FiniteWalk.done (guard i) (inside i j) s.
Proof.
 intros D. apply (Stuck.forever (blocked i j));[intros s A;exact A| |].
 - intros s [A _]. destruct (has_key _ _ _ A) as [x [X H]].
   pose proof (SixShift.test _ _ _ X) as T;rewrite <-H in T;exact T.
 - intros s r t P [A [z Z]] E H.
   destruct (has_key _ _ _ A) as [x [X L]].
   unfold inside in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   rewrite fix_clock_evaluate in E. destruct (evaluate (run i,s)) as [h u] eqn:F.
   assert (B:h<>Some panSem.TimeOut) by (intro Y;subst h;injection E as R T;subst;contradiction).
   destruct (shrink _ _ _ _ _ P X F B) as [-> [m U]].
   assert (J:at_key u j z) by (rewrite U;apply Stuck.same;assumption).
   destruct (SixShift.reduce _ _ _ _ _ (proper_end _ _ _ _ F P) J E H) as [-> [n ->]].
   split;[reflexivity|split;[|exists (half_mod z);apply Stuck.set]].
   assert (K:at_key (Carried.update u j (repr (half_mod z)) n) i (half x)).
   { apply Stuck.same;[exact (not_eq_sym D)|rewrite U;apply Stuck.set]. }
   rewrite (found _ _ _ K),numeric,<- L;reflexivity.
Qed.
Lemma consistent i s t : Frame.same i s t -> peek i t=peek i s.
Proof. unfold Frame.same,peek;intros H;rewrite H;reflexivity. Qed.
Theorem steps i j k : i<>j -> i<>k -> j<>k ->
 chain 384 (guard i) (inside i j) (peek i) (peek k).
Proof.
 intros D U V. constructor.
 - unfold inside,run,scale;Falls.derive.
 - intros s n A. destruct (has_key _ _ _ A) as [x [_ ->]];apply SixLimbs.bounds.
 - intros s n A L. destruct (has_key _ _ _ A) as [x [X ->]].
   pose proof (SixShift.test _ _ _ X) as T. unfold Contract.test in T.
   destruct (value x mod 2=?0) eqn:B;[rewrite L in T;discriminate T|apply N.eqb_neq in B;lia].
 - intros s t P E. destruct (AtZero.join _ _ _ _ E) as [u [A B]].
   destruct (unary (dec_clock s) u i _ (routine guestFn_bls_fp_shr1) code_bls_fp_shr1 P A) as [x X].
   pose proof (proper_end _ _ _ _ A P) as H.
   destruct (unary u t j _ (routine guestFn_bls_fp_half_can) code_bls_fp_half_can H B) as [y Y].
   destruct (shrink (dec_clock s) u None i x P X A ltac:(discriminate)) as [_ [m R]].
   destruct (SixShift.reduce u t None j y H Y B ltac:(discriminate)) as [_ [n T]].
   exists (value x);split;[exact (found s i x X)|].
   assert (K:at_key t i (half x)).
   { rewrite T;apply Stuck.same;[exact (not_eq_sym D)|rewrite R;apply Stuck.set]. }
   split;[rewrite (found _ _ _ K),numeric;reflexivity|]. split.
   + apply consistent. exact (eq_trans (Carried.local_keep _ _ _ _ V u t B)
       (Carried.local_keep _ _ _ _ U (dec_clock s) u A)).
   + intros Z. apply (forever _ _ D _ (proper_end _ _ _ _ E P)).
     split;[rewrite (found _ _ _ K),numeric,Z;reflexivity|].
     exists (half_mod y);rewrite T;apply Stuck.set.
Qed.
