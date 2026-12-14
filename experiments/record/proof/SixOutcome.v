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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore Limb PrimeCode QuadArithmetic QuadCompare Carried AtZero DigitFlow Concludes CrossShift Yields FiniteWalk Stuck Euclid Falls Halving InversionLoop BlsCode SixLimbs SixCompare SixArithmetic SixCall SixYield SixShift SixChain.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x y:Six) (i j k:varname).
Definition uName:=strlit "u".
Definition vName:=strlit "v".
Definition x1:=strlit "x1".
Definition x2:=strlit "x2".
Definition ult:=strlit "ult".
Definition shape6 n := panLang.RStruct [RField 0 (ref n);RField 1 (ref n);RField 2 (ref n);
 RField 3 (ref n);RField 4 (ref n);RField 5 (ref n)].
Definition part i j k l n := DecCall n extended (strlit "bls_fp_sub_raw") [ref i;ref j]
 (Seq (Assign Local i (shape6 n)) (written k (strlit "bls_fp_sub") [ref k;ref l])).
Definition decide_uv := DecCall ult One (strlit "bls_fp_lt_raw") [ref uName;ref vName]
 (If (Cmp Equal (ref ult) (lit 0)) (part uName vName x1 x2 (strlit "d")) (part vName uName x2 x1 (strlit "e"))).
Lemma here s t i j v x : j<>i -> at_key s i x -> at_key (Carried.update s j v t) i x.
Proof. exact (Stuck.same i j s t v (repr x)). Qed.
Lemma result s t i j k l n x y : i<>j -> k<>i -> k<>j -> n<>i -> n<>j ->
 proper s-> at_key s i x -> at_key s j y -> value y<=value x ->
 evaluate (part i j k l n,s)=(None,t) ->
 peek i t=Some (value x-value y) /\ peek j t=Some (value y).
Proof.
 intros D U V L R P X Y H E. unfold part in E.
 destruct (Carried.action _ _ _ _ _ _ _ E) as (v&u&h&->&F&_&G).
 destruct (F _ _ (SixCall.minus s (ref i) (ref j) P)) as (a&b&A&B&->).
 pose proof (SixCall.unique s (ref i) a x A X) as Q;subst a.
 pose proof (SixCall.unique s (ref j) b y B Y) as Q;subst b.
 set (m:=Carried.update s n (SixArithmetic.sub x y) u) in *.
 clear E. destruct (AtZero.join _ _ _ _ G) as [o [E K]].
 assert (J:eval m (shape6 n)=Some (repr (difference x y))).
 { unfold shape6. cbn [eval OPT_MMAP ref]. assert (L0:FLOOKUP (locals m) n=Some (SixArithmetic.sub x y)) by apply Stuck.set.
   rewrite L0.
   reflexivity. }
 pose proof (written_value _ _ _ _ _ J E) as W;subst o.
 set (o:=set_var i (repr (difference x y)) m) in *.
 rewrite (consistent _ _ _ (Carried.restored i n s h (not_eq_sym L))),
         (consistent _ _ _ (Carried.restored j n s h (not_eq_sym R))),
         (consistent _ _ _ (Carried.local_keep _ _ _ _ U o h K)),
         (consistent _ _ _ (Carried.local_keep _ _ _ _ V o h K)).
 assert (Z:at_key o i (difference x y)) by exact (Stuck.set i m m _).
 assert (T:at_key o j y) by exact (here m m j i _ _ D (here s u j n _ _ R Y)).
 rewrite (found _ _ _ Z),(found _ _ _ T).
 pose proof (SixLimbs.minus _ _ H);split;[f_equal;lia|reflexivity].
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
 Contract.test (Carried.update s ult (SixCall.compare x y) t) (Cmp Equal (ref ult) (lit 0))
 (negb (value x<?value y)).
Proof. unfold SixCall.compare,less,bit;destruct (_<?_);reflexivity. Qed.
Theorem subtract : outcome (peek uName) (peek vName) decide_uv.
Proof.
 intros s t P E. unfold decide_uv in E.
 destruct (Carried.action _ _ _ _ _ _ _ E) as (v&u&n&->&F&D&G).
 destruct (F _ _ (smaller s (ref uName) (ref vName) P)) as (x&y&R&T&->).
 exists (value x),(value y). split;[exact (found _ _ _ R)|split;[exact (found _ _ _ T)|]].
 set (m:=Carried.update s ult (SixCall.compare x y) u) in *.
 pose proof (select _ _ _ _ _ (branch s u x y) G) as H. fold m in H.
 assert (A:at_key m uName x) by (apply here;[discriminate|exact R]).
 assert (B:at_key m vName y) by (apply here;[discriminate|exact T]).
 rewrite (saved s n uName ltac:(discriminate)),(saved s n vName ltac:(discriminate)).
 destruct (value x<?value y) eqn:L.
 - apply N.ltb_lt in L;right;split;[lia|].
   destruct (result m n vName uName x2 x1 (strlit "e") y x ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) (D P) B A ltac:(lia) H);auto.
 - apply N.ltb_ge in L;left;split;[lia|].
   exact (result m n uName vName x1 x2 (strlit "d") x y ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) (D P) A B L H).
Qed.
