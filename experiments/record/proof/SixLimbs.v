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
From Candidate.Round Require Import Mapped WordData DigitStore Limb.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Record Six := mk {l0:word 64;l1:word 64;l2:word 64;l3:word 64;l4:word 64;l5:word 64}.
Definition repr (x:Six) := panSem.RStruct [V (l0 x);V (l1 x);V (l2 x);V (l3 x);V (l4 x);V (l5 x)].
Definition components:= Comb [One;One;One;One;One;One].
Definition extended:= Comb [One;One;One;One;One;One;One].
Lemma typed v : shape_of (a:=64) v=components ->exists x,v=repr x.
Proof.
 destruct v as [u|vs|];try discriminate.
 destruct vs as [|[[a]| | ] vs];try discriminate.
 destruct vs as [|[[b]| | ] vs];try discriminate.
 destruct vs as [|[[c]| | ] vs];try discriminate.
 destruct vs as [|[[d]| | ] vs];try discriminate.
 destruct vs as [|[[e]| | ] vs];try discriminate.
 destruct vs as [|[[f]| | ] vs];try discriminate.
 destruct vs;try discriminate.
 intros;exists (mk a b c d e f);reflexivity.
Qed.
Definition modulus := 2^384.
Definition value x := w2n (l0 x)+base*(w2n (l1 x)+base*(w2n (l2 x)+base*(w2n (l3 x)+base*(w2n (l4 x)+base*w2n (l5 x))))).
Lemma bounds x : value x<modulus.
Proof.
 pose proof (word_span (l0 x));pose proof (word_span (l1 x));
 pose proof (word_span (l2 x));pose proof (word_span (l3 x));
 pose proof (word_span (l4 x));pose proof (word_span (l5 x)).
 unfold value,base,modulus;lia.
Qed.
Definition neg x := mk (invert (l0 x)) (invert (l1 x)) (invert (l2 x)) (invert (l3 x)) (invert (l4 x)) (invert (l5 x)).
Lemma negative x : value (neg x)+value x+1=modulus.
Proof.
 pose proof (inverted (l0 x));pose proof (inverted (l1 x));
 pose proof (inverted (l2 x));pose proof (inverted (l3 x));
 pose proof (inverted (l4 x));pose proof (inverted (l5 x)).
 unfold value,modulus;cbn [neg l0 l1 l2 l3 l4 l5];unfold base in *;lia.
Qed.
Definition o0 x y c := add (l0 x) (l0 y) c.
Definition o1 x y c := add (l1 x) (l1 y) (snd (o0 x y c)).
Definition o2 x y c := add (l2 x) (l2 y) (snd (o1 x y c)).
Definition o3 x y c := add (l3 x) (l3 y) (snd (o2 x y c)).
Definition o4 x y c := add (l4 x) (l4 y) (snd (o3 x y c)).
Definition o5 x y c := add (l5 x) (l5 y) (snd (o4 x y c)).
Definition result x y c := mk (fst (o0 x y c)) (fst (o1 x y c)) (fst (o2 x y c)) (fst (o3 x y c)) (fst (o4 x y c)) (fst (o5 x y c)).
Definition flag x y c := snd (o5 x y c).
Lemma sum x y c : w2n c<=1 -> w2n (flag x y c)<=1 /\
 value (result x y c)+modulus*w2n (flag x y c)=value x+value y+w2n c.
Proof.
 intro H.
 destruct (carry (l0 x) (l0 y) _ H) as [A J].
 destruct (carry (l1 x) (l1 y) _ A) as [B K].
 destruct (carry (l2 x) (l2 y) _ B) as [C L].
 destruct (carry (l3 x) (l3 y) _ C) as [D M].
 destruct (carry (l4 x) (l4 y) _ D) as [E O].
 destruct (carry (l5 x) (l5 y) _ E) as [F P].
 split;[exact F|].
 unfold value,modulus,flag,result,o5,o4,o3,o2,o1,o0;cbn [l0 l1 l2 l3 l4 l5];unfold base in *;lia.
Qed.
Definition difference x y := result x (neg y) (W 1).
Lemma minus x y : value y<=value x -> value (difference x y)+value y=value x.
Proof.
 intro H. unfold difference. pose proof (bounds (result x (neg y) (W 1))).
 destruct (sum x (neg y) (W 1) ltac:(change (1<=1);lia)) as [B C].
 change (w2n (W 1)) with 1 in C. pose proof (negative y). unfold modulus in *;lia.
Qed.
