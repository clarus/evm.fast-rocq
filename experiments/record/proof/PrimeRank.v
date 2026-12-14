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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration ZeroProduct ZeroCalls DigitStore DigitOut Limb PrimeCode QuadArithmetic QuadCompare QuadCall Carried AtZero DigitFlow Concludes Progress PrimeStep.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Implicit Types (x:Quad).
Definition pivot := 9223372036854775808.
Definition negative := Cmp Less (ref cName) (lit 0).
Definition positive := Cmp Less (lit 0) (ref cName).
Definition residue s := match FLOOKUP (locals s) rName with
 |Some (panSem.RStruct [Val (Word a);Val (Word b);Val (Word c);Val (Word d)])=>value (mk a b c d)
 |_=>0 end.
Lemma known s x : stored s x -> residue s=value x.
Proof. unfold stored,contains,residue. intros E. rewrite E. destruct x;reflexivity. Qed.
Definition units (x:N) := if x<?value prime then 1 else 0.
Definition debt s := 2*(pivot-Credits.value true cName s)+units (residue s).
Definition surplus s := 2*(Credits.value true cName s-pivot)+(1-units (residue s)).
Lemma size : modulus<=value prime+value prime.
Proof. vm_compute;discriminate. Qed.
Lemma cost n : units n<=1.
Proof. unfold units;destruct (_<?_);lia. Qed.
Lemma raised x w : ReachGuard.index true w<pivot ->
 2*(pivot-ReachGuard.index true (word_add w (carry x)))+units (value (up x)) <
 2*(pivot-ReachGuard.index true w)+units (value x).
Proof.
 intros H. destruct (Limb.sum x prime (W 0) ltac:(change (0<=1);lia)) as [B E].
 change (w2n (W 0)) with 0 in E;rewrite N.add_0_r in E;fold (up x) (carry x) in E.
 fold (carry x) in B.
 destruct (N.eq_dec (w2n (carry x)) 0) as [U|U].
 - assert (A:carry x=W 0) by (rewrite <- U;apply eq_sym,id_n).
   rewrite U,N.mul_0_r in E.
   assert (K:word_add w (carry x)=w) by (rewrite A;unfold word_add;change (w2n (W 0)) with 0;rewrite N.add_0_r,n2w_w2n;reflexivity).
   rewrite K. pose proof (bounds (up x)). pose proof size. unfold units.
   rewrite (proj2 (N.ltb_lt (value x) (value prime)) ltac:(lia)),(proj2 (N.ltb_ge (value (up x)) (value prime)) ltac:(lia));lia.
 - assert (A:carry x=W 1) by (rewrite <- (id_n (carry x));replace (w2n (carry x)) with 1 by lia;reflexivity).
   rewrite A,ReachGuard.advance by (unfold pivot,last in *;lia).
   pose proof (cost (value (up x)));lia.
Qed.
Lemma lowered x w : pivot<ReachGuard.index true w ->
 2*(ReachGuard.index true (word_sub w (less x prime))-pivot)+(1-units (value (difference x prime))) <
 2*(ReachGuard.index true w-pivot)+(1-units (value x)).
Proof.
 intro H. unfold less,bit. destruct (value x<?value prime) eqn:L.
 - pose proof (ReachGuard.retreat true w ltac:(unfold pivot in *;lia)) as J.
   change (n2w 1:word 64) with (W 1) in J. lia.
 - apply N.ltb_ge in L. pose proof (Limb.minus x prime L).
   assert (K:word_sub w (W 0)=w).
   { apply word_eq_w2n. rewrite word_sub_w2n.
     - change (w2n (W 0)) with 0;lia.
     - rewrite word_ls_w2n;apply N.leb_le;change (w2n (W 0)) with 0;lia. }
   rewrite K. pose proof (bounds x);pose proof size. unfold units.
   rewrite (proj2 (N.ltb_ge (value x) _) L),(proj2 (N.ltb_lt (value (difference x prime)) (value prime)) ltac:(lia));lia.
Qed.
Theorem less_zero : rank negative grow debt (2*pivot+1).
Proof.
 split;[intros;unfold debt;pose proof (cost (residue s));lia|].
 intros s P G. destruct (ReachGuard.test true (ref cName) (lit 0) s G) as (w&z&C&Z&H).
 change (Some (ValWord (W 0))=Some (ValWord z)) in Z;injection Z as Z;subst z.
 change (ReachGuard.index true w<pivot) in H.
 unfold debt;rewrite (value_has true s cName w C). split;[lia|].
 intros r t E R.
 assert (A:ends grow) by (unfold grow;Concludes.derive).
 pose proof (A _ _ _ E R) as X;subst r.
 destruct (addition (dec_clock s) t w P C E) as (x&D&T&V).
 rewrite (known s x D),(known _ _ T),(value_has true _ _ _ V). apply raised,H.
Qed.
Theorem more_zero : rank positive shrink surplus (2*pivot+1).
Proof.
 split.
 - intros s P. unfold surplus,Credits.value. destruct (FLOOKUP _ _) as [[[w]| | ]|];try lia.
   pose proof (ReachGuard.span true w);unfold last,pivot in *;lia.
 - intros s P G. destruct (ReachGuard.test true (lit 0) (ref cName) s G) as (z&w&Z&C&H).
   change (Some (ValWord (W 0))=Some (ValWord z)) in Z;injection Z as Z;subst z.
   change (pivot<ReachGuard.index true w) in H.
   unfold surplus;rewrite (value_has true s cName w C). split;[lia|].
   intros r t E R. assert (A:ends shrink) by (unfold shrink;Concludes.derive).
   pose proof (A _ _ _ E R) as X;subst r.
   destruct (subtraction (dec_clock s) t w P C E) as (x&D&T&V).
   rewrite (known s x D),(known _ _ T),(value_has true _ _ _ V). apply lowered,H.
Qed.
