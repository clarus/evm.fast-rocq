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
From Candidate.Round Require Import Mapped Charge Progress WordData Contract Invoke Carried AtZero JumpStep MergeMove Meter Scoped Walks HeaderRange MergeInner MergeClip MergePath.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition zero x s := has x (W 0) s.
Definition completes p s := exists t,evaluate (p,s)=(None,t) /\ zero leftName t.
Definition core p q r :=
 Dec ix One (ref leftName) (Dec j One (ref mid) (Dec k One (ref leftName)
 (Seq (While pairTest p)
 (Seq (While (below ix mid) q)
 (Seq (While (below j rightName) r) (Assign Local leftName (ref rightName))))))).
Lemma wrap x e p s : leftName<>x -> gives s e (W 0) ->
 completes p (set_var x (V (W 0)) s) -> completes (Dec x One e p) s.
Proof.
 intros D A [t [F Y]]. exists (restore x s t). split;[|apply returned;assumption].
 rewrite evaluate_unfold;cbn [evaluate_body]. unfold gives in A;rewrite A.
 destruct (bool_decide _) as [ ] eqn:G.
 - change (match evaluate (p,set_var x (V (W 0)) s) with (z,u)=>(z,restore x s u) end=(None,restore x s t)).
   rewrite F;reflexivity.
 - unfold bool_decide in G;destruct (decide _) in G;[discriminate|exfalso;apply n;reflexivity].
Qed.
Lemma passed p q s : evaluate (p,s)=(None,s) -> completes q s -> completes (Seq p q) s.
Proof.
 intros A (t&F&H). exists t;split;[|assumption].
 rewrite evaluate_unfold;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact F.
Qed.
Lemma no_test e p s : Contract.test s e false -> evaluate (While e p,s)=(None,s).
Proof.
 intros A;rewrite evaluate_unfold;cbn [evaluate_body]. unfold Contract.test in A;rewrite A;reflexivity.
Qed.
Lemma stopped x y s : zero x s -> zero y s -> Contract.test s (below x y) false.
Proof.
 intros X Y;exact (WordData.compare s Less (ref x) (ref y) (W 0) (W 0) X Y).
Qed.
Lemma empty y s n : has lim (W n) s -> zero y s -> n<2^64 -> evaluate (cap y,s)=(None,s).
Proof.
 intros A B H. unfold cap. rewrite evaluate_unfold;cbn [evaluate_body].
 pose proof (WordData.lower s (ref lim) (ref y) n 0 A B H ltac:(lia)) as K.
 rewrite N.ltb_irrefl in K || replace (n<?0) with false in K by (symmetry;apply N.ltb_ge;lia).
 unfold Contract.test in K. rewrite K. change (evaluate (Skip,s)=(None,s));rewrite evaluate_unfold;reflexivity.
Qed.
Lemma finish s : zero leftName s -> zero rightName s ->
 completes (Assign Local leftName (ref rightName)) s.
Proof.
 intros X Y. exists (set_var leftName (V (W 0)) s). split;[|apply WordData.local].
 rewrite evaluate_unfold;cbn [evaluate_body]. change (eval _ (ref rightName)) with (FLOOKUP (locals s) rightName).
 unfold zero,has in X,Y;rewrite Y. unfold is_valid_value,lookup_kvar;cbn beta iota;rewrite X.
 destruct (bool_decide _) eqn:G;[reflexivity|]. unfold bool_decide in G;destruct (decide _) in G;congruence.
Qed.
Ltac has_zero := unfold zero;repeat first [assumption|apply WordData.local|apply fresh_scope;[discriminate|]].
Lemma suffix s p q r : zero leftName s -> zero mid s -> zero rightName s -> completes (core p q r) s.
Proof.
 intros A B C;unfold zero in *. unfold core.
 do 3 (apply wrap;[discriminate|apply WordData.var;has_zero|]).
 apply passed;[apply no_test;apply (test_pair _ _ _ false false);apply stopped;has_zero|].
 do 2 (apply passed;[apply no_test;apply stopped;has_zero|]).
 apply finish;has_zero.
Qed.
Lemma self s n p q r : n<2^64 -> MergeClip.fields n 0 s -> zero leftName s ->
 completes (merge (core p q r)) s.
Proof.
 intros L [A B] C;unfold zero in C. unfold merge,stage.
 do 2 (apply wrap;[discriminate|change (W 0) with (W (0+0));apply WordData.add_n;apply WordData.var;has_zero|];
   apply passed;[apply (empty _ _ n);[has_zero|has_zero|exact L]|]).
 apply suffix;has_zero.
Qed.
