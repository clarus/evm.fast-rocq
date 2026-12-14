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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore DigitOut Limb PrimeCode QuadArithmetic QuadCompare QuadCall Carried AtZero DigitFlow Concludes CrossShift Yields FiniteWalk Stuck Euclid Falls Halving InversionLoop QuadYield QuadShift QuadZero QuadChain.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Quad) (i j k:varname).
Definition uName:=strlit "u".
Definition vName:=strlit "v".
Definition x1:=strlit "x1".
Definition x2:=strlit "x2".
Definition ult:=strlit "ult".
Definition part i j k l :=
 Seq (written i (strlit "u256_sub") [ref i;ref j])
 (written k (strlit "mod_sub") [ref k;ref l;ref modulusName]).
Definition decide_uv := DecCall ult One (strlit "u256_lt") [ref uName;ref vName]
 (If (Cmp Equal (ref ult) (lit 0)) (part uName vName x1 x2) (part vName uName x2 x1)).
Lemma here s t i j v x : j<>i -> at_key s i x -> at_key (Carried.update s j v t) i x.
Proof. exact (Stuck.same i j s t v (repr x)). Qed.
Lemma result s t i j k l x y : i<>j -> k<>i -> k<>j ->
 proper s-> at_key s i x -> at_key s j y -> value y<=value x ->
 evaluate (part i j k l,s)=(None,t) ->
 peek i t=Some (value x-value y) /\ peek j t=Some (value y).
Proof.
 intros D U V P X Y H E. destruct (AtZero.join _ _ _ _ E) as [m [A B]].
 destruct (Carried.direct _ _ _ _ _ A) as (v&n&->&F).
 destruct (F _ _ (QuadCall.minus s (ref i) (ref j) P)) as (a&b&R&T&->).
 pose proof (QuadCall.unique s (ref i) a x R X) as Q;subst a.
 pose proof (QuadCall.unique s (ref j) b y T Y) as Q;subst b.
 set (m:=Carried.update s i (QuadCall.sub x y) n) in *.
 rewrite (consistent _ _ _ (Carried.local_keep _ _ _ _ U m t B)),
         (consistent _ _ _ (Carried.local_keep _ _ _ _ V m t B)).
 assert (Z:at_key m i (difference x y)) by apply Stuck.set.
 rewrite (found _ _ _ Z),(found m j y (here _ _ _ _ _ _ D Y)).
 pose proof (Limb.minus _ _ H);split;[f_equal;lia|reflexivity].
Qed.
Lemma saved s t i : i<>ult -> peek i (restore ult s t)=peek i t.
Proof. intro D;exact (consistent _ _ _ (Carried.restored i ult s t D)). Qed.
Lemma select s t p q (k:bool) : Contract.test s (Cmp Equal (ref ult) (lit 0)) k ->
 evaluate (If (Cmp Equal (ref ult) (lit 0)) p q,s)=(None,t) ->
 evaluate ((if k then p else q),s)=(None,t).
Proof.
 intros A E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold Contract.test in A;rewrite A in E;destruct k;exact E.
Qed.
Lemma branch s t x y :
 Contract.test (Carried.update s ult (QuadCall.compare x y) t) (Cmp Equal (ref ult) (lit 0))
 (negb (value x<?value y)).
Proof. unfold QuadCall.compare,less,bit;destruct (_<?_);reflexivity. Qed.
Theorem subtract : outcome (peek uName) (peek vName) decide_uv.
Proof.
 intros s t P E. unfold decide_uv in E.
 destruct (Carried.action _ _ _ _ _ _ _ E) as (v&u&n&->&F&D&G).
 destruct (F _ _ (smaller s (ref uName) (ref vName) P)) as (x&y&R&T&->).
 exists (value x),(value y). split;[exact (found _ _ _ R)|split;[exact (found _ _ _ T)|]].
 set (m:=Carried.update s ult (QuadCall.compare x y) u) in *.
 pose proof (select _ _ _ _ _ (branch s u x y) G) as H. fold m in H.
 assert (A:at_key m uName x) by (apply here;[discriminate|exact R]).
 assert (B:at_key m vName y) by (apply here;[discriminate|exact T]).
 rewrite (saved s n uName ltac:(discriminate)),(saved s n vName ltac:(discriminate)).
 destruct (value x<?value y) eqn:L.
 - apply N.ltb_lt in L;right;split;[lia|].
   destruct (result m n vName uName x2 x1 y x ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      (D P) B A ltac:(lia) H);auto.
 - apply N.ltb_ge in L;left;split;[lia|].
   exact (result m n uName vName x1 x2 x y ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      (D P) A B L H).
Qed.
