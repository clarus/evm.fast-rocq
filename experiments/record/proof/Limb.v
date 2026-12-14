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
From Candidate.Round Require Import Mapped WordData DigitStore.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Record Quad := mk {l0:word 64;l1:word 64;l2:word 64;l3:word 64}.
Definition repr (x:Quad) := four (l0 x) (l1 x) (l2 x) (l3 x).
Definition base := 18446744073709551616.
Definition modulus := 2^256.
Definition value x := w2n (l0 x)+base*(w2n (l1 x)+base*(w2n (l2 x)+base*w2n (l3 x))).
Lemma bounds x : value x<modulus.
Proof.
 pose proof (word_span (l0 x));pose proof (word_span (l1 x));
 pose proof (word_span (l2 x));pose proof (word_span (l3 x)).
 unfold value,base,modulus;lia.
Qed.
Definition invert a := word_xor a (word_sub (W 0) (W 1)).
Lemma inverted a : w2n (invert a)+w2n a+1=base.
Proof.
 unfold invert,word_xor. rewrite w2n_n2w.
 change (N.lnot (w2n a) 64 mod base + w2n a + 1=base).
 pose proof (word_span a) as H.
 rewrite N.lnot_sub_low,N.ones_equiv.
 - unfold base;rewrite N.mod_small by lia;lia.
 - destruct (N.eq_dec (w2n a) 0) as [E|E];[rewrite E;reflexivity|].
   apply N.log2_lt_pow2;lia.
Qed.
Definition bit (p:bool) := if p then W 1 else W 0.
Definition add a b c := backend_common.word_add_carry a b c.
Lemma carry a b c : w2n c<=1 ->
 w2n (snd (add a b c))<=1 /\
 w2n (fst (add a b c))+base*w2n (snd (add a b c))=w2n a+w2n b+w2n c.
Proof.
 intros C. unfold add,backend_common.word_add_carry.
 replace (if decide (c=n2w 0) then 0 else 1) with (w2n c).
 2:{ destruct (decide _) as [->|D];[reflexivity|].
     assert (w2n c<>0) by (intro H;apply D;rewrite <- H,n2w_w2n;reflexivity);lia. }
 pose proof (word_span a);pose proof (word_span b).
 set (r:=w2n a+w2n b+w2n c).
 change (dimword 64) with base.
 destruct (base<=?r) eqn:G;cbn [fst snd].
 - apply N.leb_le in G. change (w2n (n2w 1:word 64)) with 1.
   rewrite w2n_n2w. change (dimword 64) with base. replace (r mod base) with (r-base).
   + split;lia.
   + eapply N.mod_unique with (q:=1);unfold r,base in *;lia.
 - apply N.leb_gt in G. change (w2n (n2w 0:word 64)) with 0.
   rewrite w2n_n2w. change (dimword 64) with base. rewrite N.mod_small by lia. split;lia.
Qed.
Definition neg x := mk (invert (l0 x)) (invert (l1 x)) (invert (l2 x)) (invert (l3 x)).
Lemma negative x : value (neg x)+value x+1=modulus.
Proof.
 pose proof (inverted (l0 x));pose proof (inverted (l1 x));
 pose proof (inverted (l2 x));pose proof (inverted (l3 x)).
 unfold value,modulus;cbn [neg l0 l1 l2 l3];unfold base in *;lia.
Qed.
Definition o0 x y c := add (l0 x) (l0 y) c.
Definition o1 x y c := add (l1 x) (l1 y) (snd (o0 x y c)).
Definition o2 x y c := add (l2 x) (l2 y) (snd (o1 x y c)).
Definition o3 x y c := add (l3 x) (l3 y) (snd (o2 x y c)).
Definition result x y c := mk (fst (o0 x y c)) (fst (o1 x y c)) (fst (o2 x y c)) (fst (o3 x y c)).
Definition flag x y c := snd (o3 x y c).
Lemma sum x y c : w2n c<=1 -> w2n (flag x y c)<=1 /\
 value (result x y c)+modulus*w2n (flag x y c)=value x+value y+w2n c.
Proof.
 intro H.
 destruct (carry (l0 x) (l0 y) _ H) as [A J].
 destruct (carry (l1 x) (l1 y) _ A) as [B K].
 destruct (carry (l2 x) (l2 y) _ B) as [C L].
 destruct (carry (l3 x) (l3 y) _ C) as [D M].
 split;[exact D|].
 unfold value,modulus,flag,result,o3,o2,o1,o0;cbn [l0 l1 l2 l3];unfold base in *;lia.
Qed.
Definition difference x y := result x (neg y) (W 1).
Lemma minus x y : value y<=value x -> value (difference x y)+value y=value x.
Proof.
 intro H. unfold difference. pose proof (bounds (result x (neg y) (W 1))).
 destruct (sum x (neg y) (W 1) ltac:(change (1<=1);lia)) as [B C].
 change (w2n (W 1)) with 1 in C. pose proof (negative y). unfold modulus in *;lia.
Qed.
