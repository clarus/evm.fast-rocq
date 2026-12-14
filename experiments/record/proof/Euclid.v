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
From Candidate.Round Require Import Mapped.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Definition bits n := if n=?0 then 0 else 1+N.log2 n.
Lemma bits_size a n : a<2^n -> bits a<=n.
Proof.
 intros A;unfold bits. destruct (a=?0) eqn:E;[lia|].
 apply N.eqb_neq in E;apply N.log2_lt_pow2 in A;lia.
Qed.
Lemma bits_le a b : a<=b -> bits a<=bits b.
Proof.
 intro H;pose proof (N.log2_le_mono _ _ H);unfold bits.
 destruct (a=?0) eqn:E;[lia|]. apply N.eqb_neq in E. rewrite (proj2 (N.eqb_neq b 0)) by lia;lia.
Qed.
Lemma bits_fall a : 0<a -> bits (a/2)<bits a.
Proof.
 intro H. unfold bits. rewrite (proj2 (N.eqb_neq a 0)) by lia.
 destruct (a/2=?0) eqn:E;[lia|]. apply N.eqb_neq in E.
 assert (J:N.log2 (a/2)+1<=N.log2 a).
 { apply N.log2_le_pow2;[lia|]. rewrite N.pow_add_r.
   pose proof (N.log2_spec (a/2) ltac:(lia)) as [K _]. change (2^1) with 2;lia. }
 lia.
Qed.
Definition reduced a b := b mod 2=1 /\ (a=b \/ bits b<bits a).
Lemma stop a : a mod 2=1 -> reduced a a.
Proof. unfold reduced;auto. Qed.
Lemma join a b : reduced (a/2) b -> reduced a b.
Proof.
 intros [U V]. split;[exact U|right].
 destruct (N.eq_dec a 0) as [->|H].
 - change (0=b \/ bits b<0) in V;lia.
 - pose proof (bits_fall a ltac:(lia)). destruct V as [<-|];lia.
Qed.
Definition bonus a b := (a mod 2)*(b mod 2).
Definition fuel a b := 1+2*(bits a+bits b)+bonus a b.
Definition quota n := 2+4*n.
Lemma small a b n : a<2^n -> b<2^n -> fuel a b<=quota n.
Proof.
 intros A B. pose proof (bits_size _ _ A);pose proof (bits_size _ _ B).
 unfold fuel,quota,bonus. nia.
Qed.
Lemma flip a b : fuel a b=fuel b a.
Proof. unfold fuel,bonus;ring. Qed.
Lemma decrease a b c d : reduced a c -> reduced b d -> d<=c ->
 fuel (c-d) d < fuel a b.
Proof.
 intros [C A] [D B] L. unfold fuel,bonus.
 assert (Z:(c-d) mod 2=0) by lia. rewrite Z.
 pose proof (bits_le (c-d) c ltac:(lia)).
 destruct A as [->|],B as [->|];nia.
Qed.
Lemma decrease_right a b c d : reduced a c -> reduced b d -> c<=d ->
 fuel c (d-c) < fuel a b.
Proof. rewrite flip,(flip a b). intros A B;apply decrease;auto. Qed.
