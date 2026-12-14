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
From Candidate.Round Require Import Mapped Charge Progress Affine Access.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Definition bufferTicks := slots 32 + slots 8 + slots 8 + slots 1.
Example decimal : bufferTicks=39853227350.
Proof. reflexivity. Qed.
Definition emptyTable : Table := fun _=>None.
Lemma none_ok : @Sound HostMemory installed emptyTable.
Proof. intros f b E;discriminate E. Qed.
Lemma run e p a d : 0<d<=hi ->
 touch p (Op Add [Var Local a;Var Local ix]) ->
 motion unitUp a p=Some false ->
 motion (Plus (n2w d)) ix p=Some true ->
 charge emptyTable p=Some 0 ->
 bound (While e p) (slots d*(1+0)).
Proof.
 intros D A C E H. apply (affine _ _ _ d 0 D A).
 - exact (sum_shifts _ _ _ _ _ (fixed_var _ _ C) (shift_var _ _ _ E)).
 - apply from_cost. exact (charge_sound installed _ none_ok _ _ H).
Qed.
Ltac launch d :=
 eapply (run _ _ _ d);[unfold hi;lia|
   eapply Access.prefix;first [apply byte_write|apply word_write;first [apply scalar_const|apply scalar_load]|
      apply test_read;apply cmp_left;first [apply word_read|apply byte_read]]|
   reflexivity|reflexivity|reflexivity].
Ltac collect :=
 lazymatch goal with
 | |- bound (Dec _ _ _ _) _ => apply bind;collect
 | |- bound (Seq _ _) _ => eapply chain;[collect|collect]
 | |- bound (If _ _ _) _ => eapply fork;[collect|collect]
 | |- bound (While (Cmp NotLower _ (Op Add [_;panLang.Const (n2w ?d)])) _) _ => launch d
 | |- bound (While (Cmp Lower _ _) _) _ => launch 1
 | |- bound _ _ => apply leaf;exact I
 end.
Theorem copy : bound (routine guestFn_memcpy) bufferTicks.
Proof. cbn [routine guestFn_memcpy body]. eapply relax;[collect|reflexivity]. Qed.
Theorem zero : bound (routine guestFn_memzero) bufferTicks.
Proof. cbn [routine guestFn_memzero body]. eapply relax;[collect|reflexivity]. Qed.
Theorem equal : bound (routine guestFn_memeq) bufferTicks.
Proof. cbn [routine guestFn_memeq body]. eapply relax;[collect|reflexivity]. Qed.
Definition copyName := strlit "memcpy".
Definition zeroName := strlit "memzero".
Definition equalName := strlit "memeq".
Theorem copy_cost : callee copyName bufferTicks.
Proof. exact (as_callee _ _ _ copy_binding copy). Qed.
Theorem zero_costs : callee zeroName bufferTicks.
Proof. exact (as_callee _ _ _ zero_binding zero). Qed.
Local Transparent installed.
Theorem equal_binding : FLOOKUP installed equalName=binding guestFn_memeq.
Proof. exact (eq_refl (binding guestFn_memeq) <: FLOOKUP installed equalName=binding guestFn_memeq). Qed.
Local Opaque installed.
Theorem equal_cost : callee equalName bufferTicks.
Proof. exact (as_callee _ _ _ equal_binding equal). Qed.
