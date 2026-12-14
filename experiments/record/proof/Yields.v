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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore DigitOut Limb PrimeCode QuadArithmetic QuadCompare QuadCall Carried AtZero DigitFlow Concludes.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Definition gives_back s p (v:v 64) := forall r t,evaluate (p,s)=(r,t) ->
 r<>Some panSem.TimeOut -> r=Some (panSem.Return v).
Definition runs s f xs (a:v 64) := exists args p loc,
 OPT_MMAP (eval s) xs=Some args /\ lookup_code (code s) f args=Some (p,(loc,shape_of a)) /\
 gives_back (set_locals loc (dec_clock s)) p a.
Lemma result s e v : eval s e=Some v ->
 (size_of_sh_with_ctxt (structs s) (shape_of v)<=?32)=true ->
 gives_back s (panLang.Return e) v.
Proof.
 intros A B r t E H;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite A,B in E;injection E as R T;subst;reflexivity.
Qed.
Lemma choose s e p q v k : Contract.test s e k ->
 (k=true -> gives_back s p v) -> (k=false -> gives_back s q v) ->
 gives_back s (Seq (If e p Skip) q) v.
Proof.
 intros T A B r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold Contract.test in T;rewrite T in E. destruct k.
 - change ((let '(z,u):= evaluate (p,s) in match z with None=>evaluate (q,u)|_=> (z,u) end)=(r,t)) in E.
   destruct (evaluate (p,s)) as [[z|] u] eqn:F.
   + injection E as R U;subst;exact (A eq_refl _ _ F H).
   + specialize (A eq_refl _ _ F ltac:(discriminate));discriminate A.
 - change ((let '(z,u):= evaluate (Skip,s) in match z with None=>evaluate (q,u)|_=> (z,u) end)=(r,t)) in E.
   rewrite evaluate_unfold in E;exact (B eq_refl _ _ E H).
Qed.
Lemma declare s x sh e a p v :
 eval s e=Some a -> shape_of a=sh ->
 gives_back (set_var x a s) p v -> gives_back s (Dec x sh e p) v.
Proof.
 intros A <- D r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite A in E. rewrite (proj2 (bool_decide_spec (shape_of a=shape_of a)) eq_refl) in E.
 destruct (evaluate (p,_)) as [z u] eqn:F;injection E as R T;subst z t;exact (D _ _ F H).
Qed.
Lemma primitive s n i j k a b c p v : gives s i a -> gives s j b -> gives s k c ->
 is_valid_value s Local n (pack a b c)=true ->
 gives_back (set_var n (pack a b c) s) p v ->
 gives_back s (Seq (Primitive n AddCarry [i;j;k]) p) v.
Proof.
 intros A B C L D r t E H;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body OPT_MMAP] in E.
 unfold gives in A,B,C;rewrite A,B,C in E.
 set (v0:=pack a b c) in *.
 change ((let '(r0,u):=if is_valid_value s Local n v0 then (None,set_var n v0 s) else (Some panSem.Error,s) in match r0 with None=>evaluate (p,u)|_=> (r0,u) end)=(r,t)) in E.
 rewrite L in E;exact (D _ _ E H).
Qed.
Lemma receive s x sh f xs p a v :
 runs s f xs a ->shape_of a=sh ->
 (forall t,gives_back (Carried.update s x a t) p v) ->
 gives_back s (DecCall x sh f xs p) v.
Proof.
 intros (args&q&loc&G&L&D) <- B r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite G,L in E. destruct (clock s=?0);[injection E as R U;subst;contradiction|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (q,_)) as [z u] eqn:F.
 assert (Z:z<>Some panSem.TimeOut) by (intro Y;subst z;injection E as R U;subst;contradiction).
 pose proof (D _ _ F Z) as R;subst z.
 rewrite (proj2 (bool_decide_spec (shape_of a=shape_of a)) eq_refl) in E.
 change ((let '(z,u1):=evaluate (p,Carried.update s x a u) in (z,restore x s u1))=(r,t)) in E.
 destruct (evaluate (p,_)) as [z m] eqn:J;injection E as R T;subst z t;exact (B _ _ _ J H).
Qed.
Lemma execute s t r x f xs v : runs s f xs v ->is_valid_value s Local x v=true ->
 evaluate (written x f xs,s)=(r,t) ->r<>Some panSem.TimeOut ->
 r=None /\ exists u,t=Carried.update s x v u.
Proof.
 intros (args&q&loc&G&L&D) V E H. unfold written in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite G,L in E. destruct (clock s=?0);[injection E as R U;subst;contradiction|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (q,_)) as [z u] eqn:F.
 assert (Z:z<>Some panSem.TimeOut) by (intro Y;subst z;injection E as R U;subst;contradiction).
 pose proof (D _ _ F Z) as R;subst z.
 rewrite (proj2 (bool_decide_spec (shape_of v=shape_of v)) eq_refl),V in E.
 injection E as R T;subst;split;[reflexivity|exists u;reflexivity].
Qed.
Lemma tail s f xs v : runs s f xs v ->gives_back s (Call None f xs) v.
Proof.
 intros (args&q&loc&G&L&D) r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite G,L in E. destruct (clock s=?0);[injection E as R U;subst;contradiction|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (q,_)) as [z u] eqn:F.
 assert (Z:z<>Some panSem.TimeOut) by (intro Y;subst z;injection E as R U;subst;contradiction).
 pose proof (D _ _ F Z) as R;subst z.
 rewrite (proj2 (bool_decide_spec (shape_of v=shape_of v)) eq_refl) in E.
 injection E as R T;subst;reflexivity.
Qed.
