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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore DigitOut Limb PrimeCode QuadArithmetic QuadCompare QuadCall Carried AtZero DigitFlow Concludes CrossShift Yields FiniteWalk Stuck Euclid Falls Halving InversionLoop QuadYield QuadShift.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Quad) (i j k:varname).
Definition well s j := exists x y,at_key s j x /\ at_key s modulusName y.
Definition blocked i j s := peek i s=Some 0 /\ well s j.
Definition run j := written j (strlit "mod_half") [ref j;ref modulusName].
Lemma typed_call s t j : proper s->evaluate (run j,s)=(None,t) -> well s j.
Proof.
 intros P E. unfold run,written in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:G;[|discriminate E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|discriminate E].
 cbn [OPT_MMAP] in G. destruct (eval s (ref j)) as [a|] eqn:A;[|discriminate G].
 destruct (eval s (ref modulusName)) as [b|] eqn:B;[|discriminate G].
 injection G as G;subst args.
 unfold lookup_code in L;rewrite (proj1 P),code_mod_half in L;cbn [binding guestFn_mod_half] in L.
 destruct (_ && _)%bool eqn:T in L;[|discriminate L].
 apply Bool.andb_true_iff in T as [_ M];apply bool_decide_spec in M.
 assert (W:shape_of a=components /\ shape_of b=components).
 { cbn [params] in M;unfold components;repeat match goal with J : list.LIST_REL _ (_::_) _ |- _ => inversion J;clear J;subst end;cbn [snd] in *;split;congruence. }
 destruct (four_shape _ (proj1 W)) as (a0&a1&a2&a3&->),(four_shape _ (proj2 W)) as (b0&b1&b2&b3&->).
 exists (mk a0 a1 a2 a3),(mk b0 b1 b2 b3);split;[exact A|exact B].
Qed.
Lemma finished s t r j : j<>modulusName ->proper s->well s j->
 evaluate (run j,s)=(r,t) -> r<>Some panSem.TimeOut -> r=None /\ well t j.
Proof.
 intros D P (x&y&X&Y) E H.
 destruct (Stuck.after j _ _ s t r _ (halve s (ref j) (ref modulusName) x y P X Y)
   (ex_intro _ (repr x) (conj X eq_refl)) E H) as [-> [u ->]].
 split;[reflexivity|]. exists (half_mod x y),y;split;[apply Stuck.set|apply Stuck.same;assumption].
Qed.
Lemma forever i j : i<>j -> i<>modulusName -> j<>modulusName ->
 forall s,proper s->blocked i j s -> ~FiniteWalk.done (guard i) (inside i j) s.
Proof.
 intros D F M. apply (Stuck.forever (blocked i j));[intros s A;exact A| |].
 - intros s [A _]. destruct (has_key _ _ _ A) as [x [X H]].
   pose proof (QuadShift.test _ _ _ X) as T;rewrite <-H in T;exact T.
 - intros s r t P [A [z [y [Z Y]]]] E H.
   destruct (has_key _ _ _ A) as [x [X L]].
   unfold inside in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
   rewrite (shifted _ _ _ X) in E. unfold is_valid_value,lookup_kvar in E;cbn beta iota in E.
   unfold at_key,contains in X;rewrite X in E.
   rewrite (proj2 (bool_decide_spec (shape_of (repr (half x))=shape_of (repr x))) eq_refl) in E.
   set (m:=set_var i (repr (half x)) s).
   change (evaluate (run j,m)=(r,t)) in E.
   assert (W:well m j).
   { exists z,y;split;[exact (Stuck.same j i s s _ _ D Z)|exact (Stuck.same modulusName i s s _ _ F Y)]. }
   destruct (finished m _ _ _ M P W E H) as [-> U].
   split;[reflexivity|split;[|exact U]].
   assert (K:at_key t i (half x)).
   { unfold at_key,contains. rewrite (Carried.local_keep _ _ _ _ (not_eq_sym D) m t E).
     exact (Stuck.set i s s _). }
   rewrite (found _ _ _ K),numeric,<- L;reflexivity.
Qed.
