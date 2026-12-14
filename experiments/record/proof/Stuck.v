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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore DigitOut Limb PrimeCode QuadArithmetic QuadCompare QuadCall Carried AtZero DigitFlow Concludes CrossShift Yields FiniteWalk.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Definition completes (I:VM->Prop) p := forall s r t,proper s->I s->
 evaluate (p,s)=(r,t) ->r<>Some panSem.TimeOut -> r=None /\ I t.
Theorem forever (I:VM->Prop) e p :
 (forall s,I s -> I (dec_clock s)) ->
 (forall s,I s -> gives s e (W 1)) ->
 completes I p ->
 forall s,proper s->I s -> ~done e p s.
Proof.
 intros U G T s P J. remember (clock s) as k eqn:A;revert s A P J.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s A P J D. unfold done in D.
 pose proof (G _ J) as K. unfold gives,V,ValWord in K.
 rewrite evaluate_unfold in D;cbn [evaluate_body] in D;rewrite K in D.
 change (negb (bool_decide (W 1=n2w 0))) with true in D. cbn beta iota in D.
 destruct (clock s=?0) eqn:Z;[apply D;reflexivity|]. rewrite fix_clock_evaluate in D.
 destruct (evaluate (p,dec_clock s)) as [r t] eqn:E.
 assert (H:r<>Some panSem.TimeOut) by (intro Y;subst r;apply D;reflexivity).
 destruct (T (dec_clock s) r t P (U _ J) E H) as [-> L].
 pose proof (evaluate_clock _ _ _ _ E) as B. cbn [dec_clock clock set_clock] in B;apply N.eqb_neq in Z.
 exact (IH (clock t) ltac:(lia) t eq_refl (proper_end _ _ _ _ E P) L D).
Qed.
Lemma after x f xs s t r v : runs s f xs v ->
 (exists y,contains s x y /\ shape_of y=shape_of v) ->
 evaluate (written x f xs,s)=(r,t) -> r<>Some panSem.TimeOut ->
 r=None /\ exists u,t=Carried.update s x v u.
Proof.
 intros A [y [C F]]. apply (Yields.execute _ _ _ _ _ _ _ A).
 unfold is_valid_value,lookup_kvar;cbn beta iota. unfold contains in C;rewrite C.
 apply bool_decide_spec;symmetry;exact F.
Qed.
Lemma same x y s t v (q:panSem.v 64) : y<>x -> contains s x q -> contains (Carried.update s y v t) x q.
Proof.
 intros D A;unfold contains,Carried.update. rewrite (Carried.other _ _ _ _ D);exact A.
Qed.
Lemma set x s t v : contains (Carried.update s x v t) x v.
Proof.
 unfold contains,Carried.update;cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
