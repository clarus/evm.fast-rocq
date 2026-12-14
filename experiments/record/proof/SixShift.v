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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore Limb PrimeCode QuadArithmetic QuadCompare Carried AtZero DigitFlow Concludes CrossShift Yields FiniteWalk Stuck Euclid Falls Halving InversionLoop BlsCode SixLimbs SixCompare SixArithmetic SixCall SixYield.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Six) (i j k:varname).
Definition guard i := even (ref i).
Definition peek i s := match FLOOKUP (locals s) i with
 |Some (panSem.RStruct [Val (Word a);Val (Word b);Val (Word c);Val (Word d);Val (Word e);Val (Word f)])=>Some (value (mk a b c d e f))
 | _=>None end.
Definition at_key s i x := contains s i (repr x).
Lemma found s i x : at_key s i x ->peek i s=Some (value x).
Proof. unfold at_key,contains,peek. intros H;rewrite H;destruct x;reflexivity. Qed.
Lemma has_key s i n : peek i s=Some n ->exists x,at_key s i x /\ n=value x.
Proof.
 unfold peek. destruct (FLOOKUP _ _) as [[|xs|]|] eqn:E;try discriminate E;try discriminate.
 destruct xs as [|[[a]| | ] xs];try discriminate.
  destruct xs as [|[[b]| | ] xs];try discriminate.
  destruct xs as [|[[c]| | ] xs];try discriminate.
  destruct xs as [|[[d]| | ] xs];try discriminate.
  destruct xs as [|[[e]| | ] xs];try discriminate.
  destruct xs as [|[[f]| | ] xs];try discriminate.
 destruct xs;try discriminate.
 intros H;injection H as H;subst. exists (mk a b c d e f);split;[exact E|reflexivity].
Qed.
Lemma numeric x : value (half x)=value x/2.
Proof.
 unfold value;cbn [half l0 l1 l2 l3 l4 l5]. rewrite !combined,down.
 apply N.div_unique with (r:=w2n (l0 x) mod 2);[apply N.mod_lt;lia|].
 pose proof (N.div_mod (w2n (l0 x)) 2 ltac:(discriminate)) as P0.
 pose proof (N.div_mod (w2n (l1 x)) 2 ltac:(discriminate)) as P1.
 pose proof (N.div_mod (w2n (l2 x)) 2 ltac:(discriminate)) as P2.
 pose proof (N.div_mod (w2n (l3 x)) 2 ltac:(discriminate)) as P3.
 pose proof (N.div_mod (w2n (l4 x)) 2 ltac:(discriminate)) as P4.
 pose proof (N.div_mod (w2n (l5 x)) 2 ltac:(discriminate)) as P5.
 rewrite P0 at 1. rewrite P1 at 1. rewrite P2 at 1. rewrite P3 at 1. rewrite P4 at 1. rewrite P5 at 1.
 unfold Limb.base;change (2^63) with 9223372036854775808;ring.
Qed.
Lemma parity x : value x mod 2=w2n (l0 x) mod 2.
Proof. unfold value,Limb.base;lia. Qed.
Lemma test s i x : at_key s i x -> Contract.test s (guard i) (value x mod 2=?0).
Proof.
 intros A. rewrite parity. apply condition. unfold at_key,contains in A.
 unfold gives;cbn [eval ref];rewrite A;reflexivity.
Qed.
Definition run i := written i (strlit "bls_fp_shr1") [ref i].
Definition scale j := written j (strlit "bls_fp_half_can") [ref j].
Definition inside i j := Seq (run i) (scale j).
Lemma unary s t i f p : FLOOKUP installed f=Some ([(arg,components)],(p,components)) ->
 proper s->evaluate (written i f [ref i],s)=(None,t) ->exists x,at_key s i x.
Proof.
 intros U P E. unfold written in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:G;[|discriminate E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|discriminate E].
 cbn [OPT_MMAP] in G. destruct (eval s (ref i)) as [a|] eqn:A;[|discriminate G].
 injection G as G;subst args.
 unfold lookup_code in L;rewrite (proj1 P),U in L.
 destruct (_ && _)%bool eqn:T in L;[|discriminate L].
 apply Bool.andb_true_iff in T as [_ M];apply bool_decide_spec in M.
 assert (W:shape_of a=components).
 { inversion M;subst;cbn [snd] in *;congruence. }
 destruct (SixLimbs.typed _ W) as [x ->]. exists x;exact A.
Qed.
Lemma shrink s t r i x : proper s->at_key s i x ->
 evaluate (run i,s)=(r,t)->r<>Some panSem.TimeOut ->r=None /\ exists u,t=Carried.update s i (repr (half x)) u.
Proof.
 intros P A. apply (Stuck.after _ _ _ _ _ _ _ (SixYield.shift s (ref i) x P A)).
 exists (repr x);split;[exact A|reflexivity].
Qed.
Lemma reduce s t r j x : proper s->at_key s j x ->
 evaluate (scale j,s)=(r,t)->r<>Some panSem.TimeOut ->r=None /\ exists u,t=Carried.update s j (repr (half_mod x)) u.
Proof.
 intros P A. apply (Stuck.after _ _ _ _ _ _ _ (SixYield.halve s (ref j) x P A)).
 exists (repr x);split;[exact A|reflexivity].
Qed.
