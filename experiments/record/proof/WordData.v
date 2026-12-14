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
From Candidate.Round Require Import Mapped Progress Affine Access Contract.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Implicit Types (x y:exp 64) (w z:word 64).
Definition W n : word 64 := n2w n.
Definition V w := ValWord w.
Definition gives s x w := eval s x=Some (V w).
Lemma word_span w : w2n w<2^64.
Proof. exact (w2n_lt w). Qed.
Lemma natural n : n<2^64 -> w2n (W n)=n.
Proof. intros H. unfold W. rewrite w2n_n2w,N.mod_small;[reflexivity|exact H]. Qed.
Lemma id_n w : W (w2n w)=w.
Proof. apply n2w_w2n. Qed.
Lemma as_n s x w : gives s x w -> gives s x (W (w2n w)).
Proof. rewrite id_n;auto. Qed.
Lemma var s a w : has a w s -> gives s (ref a) w.
Proof. exact (fun H=>H). Qed.
Lemma local s a w : has a w (set_var a (V w) s).
Proof.
 unfold has;cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);[reflexivity|congruence].
Qed.
Lemma numeric s a w : has a w s -> number a s=w2n w.
Proof. unfold has,number. intros H;rewrite H. reflexivity. Qed.
Lemma add s x y w z : gives s x w -> gives s y z ->
 gives s (Op Add [x;y]) (word_add w z).
Proof. intros A B. unfold gives,V;apply sum_eval. exists w,z;auto. Qed.
Lemma add_n s x y a b : gives s x (W a) -> gives s y (W b) ->
 gives s (Op Add [x;y]) (W (a+b)).
Proof. intros A B;unfold W. rewrite <- word_add_n2w. exact (add _ _ _ _ _ A B). Qed.
Lemma sub s x y w z : gives s x w -> gives s y z ->
 gives s (Op Sub [x;y]) (word_sub w z).
Proof. unfold gives;intros A B;cbn [eval OPT_MMAP];rewrite A,B;reflexivity. Qed.
Lemma minus_n a b : b<=a -> a<2^64 -> word_sub (W a) (W b)=W (a-b).
Proof.
 intros A B. apply word_eq_w2n. rewrite word_sub_w2n.
 - rewrite !natural by lia. reflexivity.
 - rewrite word_ls_w2n,!natural by lia. apply N.leb_le;assumption.
Qed.
Lemma sub_n s x y a b : gives s x (W a) -> gives s y (W b) ->
 b<=a -> a<2^64 -> gives s (Op Sub [x;y]) (W (a-b)).
Proof. intros A B H K;rewrite <- minus_n by lia;exact (sub _ _ _ _ _ A B). Qed.
Lemma compare s c x y w z : gives s x w -> gives s y z ->
 Contract.test s (Cmp c x y) (word_cmp c w z).
Proof. unfold gives,Contract.test;intros A B. cbn [eval]. rewrite A,B;reflexivity. Qed.
Lemma eqw w z : word_cmp Equal w z=(w2n w=?w2n z).
Proof.
 cbn [word_cmp]. unfold bool_decide. destruct (decide _) as [->|H];[symmetry;apply N.eqb_refl|].
 symmetry. apply N.eqb_neq. intro A;apply H,word_eq_w2n,A.
Qed.
Lemma eq_n s x y a b : gives s x (W a) -> gives s y (W b) -> a<2^64 -> b<2^64 ->
 Contract.test s (Cmp Equal x y) (a=?b).
Proof.
 intros A B H K. pose proof (compare _ Equal _ _ _ _ A B) as E.
 rewrite eqw,!natural in E by lia;exact E.
Qed.
Lemma lower s x y a b : gives s x (W a) -> gives s y (W b) -> a<2^64 -> b<2^64 ->
 Contract.test s (Cmp Lower x y) (a<?b).
Proof.
 intros A B H K. pose proof (compare _ Lower _ _ _ _ A B) as E.
 cbn [word_cmp] in E. rewrite word_lo_w2n,!natural in E by lia;exact E.
Qed.
Lemma atleast s x y a b : gives s x (W a) -> gives s y (W b) -> a<2^64 -> b<2^64 ->
 Contract.test s (Cmp NotLower x y) (b<=?a).
Proof.
 intros A B H K. pose proof (compare _ NotLower _ _ _ _ A B) as E.
 cbn [word_cmp] in E. rewrite word_lo_w2n,!natural,N.ltb_antisym,Bool.negb_involutive in E by lia;exact E.
Qed.
Lemma lit_ok s n : gives s (lit n) (W n).
Proof. reflexivity. Qed.
Lemma cmpnz s x a : gives s x (W a) -> a<2^64 ->
 Contract.test s (Cmp NotEqual x (lit 0)) (negb (a=?0)).
Proof.
 intros A H. pose proof (compare _ NotEqual _ _ _ _ A (lit_ok s 0)) as E.
 change (Contract.test s (Cmp NotEqual x (lit 0)) (negb (word_cmp Equal (W a) (W 0)))) in E.
 rewrite eqw,!natural in E by lia;exact E.
Qed.
Lemma triple s x y (z:exp 64) a b c : eval s x=Some a -> eval s y=Some b -> eval s z=Some c ->
 eval s (panLang.RStruct [x;y;z])=Some (panSem.RStruct [a;b;c]).
Proof. intros A B C. cbn [eval OPT_MMAP];rewrite A,B,C;reflexivity. Qed.
Lemma byte_at s x w v : proper s -> gives s x w -> eval s (LoadByte x)=Some v -> mapped w.
Proof.
 intros H A E. destruct (byte_read x s H v E) as (z&D&M).
 unfold gives,V in A. rewrite A in D;injection D as D;subst;exact M.
Qed.
