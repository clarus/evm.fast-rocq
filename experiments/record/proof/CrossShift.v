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
From Candidate.Round Require Import Mapped WordData Contract DigitStore NormalBits.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
From Galette.cakeml.semantics Require Import ast.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Definition across a b := word_or (word_lsr a 1) (word_or (word_lsl b 63) (W 0)).
Lemma down a : w2n (word_lsr a 1)=w2n a/2.
Proof.
 rewrite word_lsr_n2w_div,w2n_n2w. change (dimword 64) with (2^64).
 change (2^1) with 2. pose proof (word_span a);apply N.mod_small;lia.
Qed.
Lemma raised b : w2n (word_lsl b 63)=(w2n b mod 2)*2^63.
Proof.
 unfold word_lsl. change (dimindex 64-1<?63) with false. cbn beta iota.
 rewrite w2n_n2w. change (dimword 64) with (2^64).
 symmetry. apply N.mod_unique with (q:=w2n b/2);lia.
Qed.
Lemma combined a b : w2n (across a b)=w2n a/2+(w2n b mod 2)*2^63.
Proof.
 unfold across,W. rewrite (proj1 (proj2 (proj2 (proj2 (WORD_OR_CLAUSES _))))). unfold word_or. rewrite w2n_n2w,down,raised,N.lor_comm.
 pose proof (word_span a).
 rewrite integer_word.lor_disjoint by lia. change (dimword 64) with (2^64).
 rewrite N.mod_small by lia;lia.
Qed.
Definition part i e : exp 64 := Op Or [panLang.Shift Lsr (RField i e) (lit 1);
 panLang.Shift Lsl (RField (i+1) e) (lit 63)].
Definition rest i e : exp 64 := panLang.Shift Lsr (RField i e) (lit 1).
Definition even e : exp 64 := Cmp asm.Equal (Op And [RField 0 e;lit 1]) (lit 0).
Lemma low a : w2n (word_and a (W 1))=w2n a mod 2.
Proof.
 rewrite NormalBits.and_number. change (w2n (W 1)) with (N.ones 1). apply N.land_ones.
Qed.
Lemma condition s i a : gives s (RField 0 i) a ->
 Contract.test s (even i) (w2n a mod 2=?0).
Proof.
 intros A. unfold even;rewrite <- low.
 pose proof (WordData.compare s asm.Equal (Op And [RField 0 i;lit 1]) (lit 0) (word_and a (W 1)) (W 0)) as Q.
 rewrite eqw in Q. apply Q;[|reflexivity]. unfold gives in *.
 cbn [eval OPT_MMAP lit] in *. rewrite A;reflexivity.
Qed.
