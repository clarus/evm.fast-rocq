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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration Cyclic ZeroProduct NormalBits ShiftMask RecordIO.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
From Galette.cakeml.semantics Require Import ast.
Import asm panLang WordData.
Implicit Types (a b c d w z:word 64).
Definition four a b c d := panSem.RStruct [V a;V b;V c;V d].
Definition high w := word_lsr w 32.
Lemma high_value w : w2n (high w)=w2n w/2^32.
Proof.
 unfold high;rewrite word_lsr_n2w_div,w2n_n2w. change (dimword 64) with (2^64).
 pose proof (word_span w);apply N.mod_small;lia.
Qed.
Lemma small_high w : w2n (high w)<2^32.
Proof. rewrite high_value. pose proof (word_span w);lia. Qed.
Lemma small_low w : w2n (cut w)<2^32.
Proof. rewrite NormalBits.split. apply N.mod_lt;lia. Qed.
Lemma restored w : cut w=W 0 -> high w=W 0 -> w=W 0.
Proof.
 intros A B. apply (f_equal w2n) in A,B;rewrite NormalBits.split in A;rewrite high_value in B.
 change (w2n (W 0)) with 0 in A,B. apply word_eq_w2n;rewrite natural by lia;lia.
Qed.
Lemma right s x w : gives s x w ->
 gives s (panLang.Shift Lsr x (lit 32)) (high w).
Proof. intros H;unfold gives in *;cbn [eval lit];rewrite H;reflexivity. Qed.
Definition at_pos s a i w := memory s (plus a (i*8))=Word w.
Definition digits a s := (forall i,i<8->exists w,at_pos s a i w /\ w2n w<2^32) /\
 (exists i,i<8 /\ exists w,at_pos s a i w /\ w<>W 0).
Lemma latest s a i n w : i*8=n -> at_pos (written s (plus a n) w) a i w.
Proof.
 intros <-. unfold at_pos,written;cbn [set_memory memory]. unfold UPDATE.
 destruct (decide _);[reflexivity|contradiction].
Qed.
Lemma first s a w : at_pos (written s a w) a 0 w.
Proof. rewrite <- (Cyclic.zero a) at 1;apply latest;reflexivity. Qed.
Lemma earlier s a i n w z : i*8<n -> n<2^64 ->
 at_pos s a i w -> at_pos (written s (plus a n) z) a i w.
Proof.
 intros L H A. unfold at_pos,written;cbn [set_memory memory]. unfold UPDATE.
 destruct (decide _) as [E|D];[apply distinct in E;lia|exact A].
Qed.
Definition save a b c d w s :=
 written (written (written (written (written (written (written (written s w (cut a))
  (plus w 8) (high a)) (plus w 16) (cut b)) (plus w 24) (high b))
  (plus w 32) (cut c)) (plus w 40) (high c)) (plus w 48) (cut d)) (plus w 56) (high d).
Theorem packed a b c d w s : four a b c d<>zero -> digits w (save a b c d w s).
Proof.
 intros H. unfold save.
 assert (A:at_pos (save a b c d w s) w 0 (cut a)) by
  (unfold save;do 7 (apply earlier;[lia|lia|]);apply first).
 assert (B:at_pos (save a b c d w s) w 1 (high a)) by
  (unfold save;do 6 (apply earlier;[lia|lia|]);apply latest;reflexivity).
 assert (C:at_pos (save a b c d w s) w 2 (cut b)) by
  (unfold save;do 5 (apply earlier;[lia|lia|]);apply latest;reflexivity).
 assert (D:at_pos (save a b c d w s) w 3 (high b)) by
  (unfold save;do 4 (apply earlier;[lia|lia|]);apply latest;reflexivity).
 assert (E:at_pos (save a b c d w s) w 4 (cut c)) by
  (unfold save;do 3 (apply earlier;[lia|lia|]);apply latest;reflexivity).
 assert (F:at_pos (save a b c d w s) w 5 (high c)) by
  (unfold save;do 2 (apply earlier;[lia|lia|]);apply latest;reflexivity).
 assert (G:at_pos (save a b c d w s) w 6 (cut d)) by
  (unfold save;do 1 (apply earlier;[lia|lia|]);apply latest;reflexivity).
 assert (Y:at_pos (save a b c d w s) w 7 (high d)) by
  (unfold save;do 0 (apply earlier;[lia|lia|]);apply latest;reflexivity).
 fold (save a b c d w s).
 split.
 - intros i I. assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7) by lia.
   repeat match goal with F:_ \/ _ |- _=>destruct F as [F|F] end;subst i;
   (eexists;split;[eassumption|first [apply small_high|apply small_low]]).
 - destruct (decide (cut a=W 0)) as [A0|A0];[|exists 0;split;[lia|exists (cut a);auto]].
   destruct (decide (high a=W 0)) as [A1|A1];[|exists 1;split;[lia|exists (high a);auto]].
   destruct (decide (cut b=W 0)) as [b0|b0];[|exists 2;split;[lia|exists (cut b);auto]].
   destruct (decide (high b=W 0)) as [b1|b1];[|exists 3;split;[lia|exists (high b);auto]].
   destruct (decide (cut c=W 0)) as [c0|c0];[|exists 4;split;[lia|exists (cut c);auto]].
   destruct (decide (high c=W 0)) as [c1|c1];[|exists 5;split;[lia|exists (high c);auto]].
   destruct (decide (cut d=W 0)) as [d0|d0];[|exists 6;split;[lia|exists (cut d);auto]].
   destruct (decide (high d=W 0)) as [d1|d1];[|exists 7;split;[lia|exists (high d);auto]].
   exfalso;apply H. rewrite (restored _ A0 A1),(restored _ b0 b1),(restored _ c0 c1),(restored _ d0 d1);reflexivity.
Qed.
