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
From Candidate.Round Require Import Mapped WordData Cyclic.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (a:word 64).
Definition volume a n := potential a 0 - potential a n.
Lemma mono a i j : i<=j -> potential a j<=potential a i.
Proof.
 intros L. assert (B:forall m n,m<=n -> tail n<=tail m) by (unfold tail;intros;lia).
 unfold potential; apply N.sub_le_mono_r,N.add_le_mono;apply B;lia.
Qed.
Lemma limit a n : volume a n<=width.
Proof. unfold volume;pose proof (cap a 0);lia. Qed.
Lemma full a : potential a 0=width.
Proof. pose proof (word_span a). unfold potential,tail,width;lia. Qed.
Lemma unit a n : n>0 -> n<2^64 -> mapped a -> 0<volume a n.
Proof.
 intros P L M. unfold volume.
 pose proof (decreases a 0 n ltac:(lia) L ltac:(rewrite zero;assumption));lia.
Qed.
Lemma shrink a i n : i<=n -> volume a i<=volume a n.
Proof. intro H;pose proof (mono a _ _ H);unfold volume;lia. Qed.
Lemma difference a i j : i+j<2^64 ->
 potential a i + potential (plus a i) j = width + potential a (i+j).
Proof.
 intros H. pose proof (word_span a).
 unfold potential. rewrite numeric_add.
 destruct (N.lt_ge_cases (w2n a+i) (2^64)) as [L|L].
 - rewrite N.mod_small by lia. rewrite !N.add_assoc.
   assert (E:tail (w2n a+i-2^64)=width).
   { replace (w2n a+i-2^64) with 0 by lia;unfold tail,width;lia. }
   rewrite E. assert (B: tail (w2n a)<=tail (w2n a+i+j-2^64)) by (unfold tail;lia).
   assert (C: tail (w2n a+i)<=tail (w2n a)) by (unfold tail;lia).
   assert (D: tail (w2n a)<=width) by (unfold tail,width;lia). lia.
 - assert (E:(w2n a+i) mod 2^64=w2n a+i-2^64).
   { replace (w2n a+i) with ((w2n a+i-2^64)+1*2^64) at 1 by lia.
     rewrite N.Div0.mod_add,N.mod_small by lia;reflexivity. }
   rewrite E. rewrite (N.add_assoc (w2n a) i j).
   assert (K:w2n a+i-2^64+j=w2n a+i+j-2^64) by lia.
   rewrite K.
   assert (B:tail (w2n a+i)=0) by (unfold tail,hi;lia).
   assert (C:tail (w2n a+i+j)=0) by (unfold tail,hi;lia).
   assert (D:tail (w2n a+i+j-2^64-2^64)=width).
   { replace (w2n a+i+j-2^64-2^64) with 0 by lia;unfold tail,width;lia. }
   rewrite B,C,D.
   assert (F:tail (w2n a)<=tail (w2n a+i+j-2^64)) by (unfold tail;lia).
   assert (G:tail (w2n a+i+j-2^64)<=tail (w2n a+i-2^64)) by (unfold tail;lia).
   assert (Y:tail (w2n a+i-2^64)<=width) by (unfold tail,width;lia).
   lia.
Qed.
Theorem split_volume a i j : i+j<2^64 ->
 volume a (i+j)=volume a i+volume (plus a i) j.
Proof.
 intro H;pose proof (difference a i j H).
 unfold volume;rewrite !full. pose proof (cap a i);pose proof (cap a (i+j)).
 pose proof (cap (plus a i) j);lia.
Qed.
