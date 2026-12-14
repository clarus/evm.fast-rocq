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
From Candidate.Round Require Import Mapped WordData.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (a b:word 64).
Definition plus a n := word_add a (W n).
Lemma zero a : plus a 0=a.
Proof. exact (proj1 WORD_ADD_0 a). Qed.
Lemma append a i j : plus (plus a i) j=plus a (i+j).
Proof. unfold plus,W. rewrite <- WORD_ADD_ASSOC,word_add_n2w;reflexivity. Qed.
Lemma cancel a i : word_sub (plus a i) a = W i.
Proof. apply WORD_ADD_SUB2. Qed.
Lemma diff a i j : i<=j -> j<2^64 -> word_sub (plus a j) (plus a i)=W (j-i).
Proof.
 intros A B. replace (plus a j) with (plus (plus a i) (j-i)) by (rewrite append;f_equal;lia).
 apply cancel.
Qed.
Lemma distinct a i j : i<2^64 -> j<2^64 -> plus a i=plus a j -> i=j.
Proof.
 intros A B E. apply (f_equal (fun w=>w2n (word_sub w a))) in E.
 cbn beta in E;rewrite !cancel,!natural in E by lia;exact E.
Qed.
Lemma same a i j : i<2^64 -> j<2^64 -> word_cmp Equal (plus a i) (plus a j)=(i=?j).
Proof.
 intros A B. unfold word_cmp,bool_decide. destruct (decide _) as [E|D].
 - pose proof (distinct _ _ _ A B E);subst;symmetry;apply N.eqb_refl.
 - symmetry. apply N.eqb_neq;intro;subst;contradiction.
Qed.
Lemma numeric_add a i : w2n (plus a i)=(w2n a+i) mod (2^64).
Proof.
 unfold plus,W,word_add. rewrite !w2n_n2w. apply N.Div0.add_mod_idemp_r.
Qed.
Lemma small_add a i : w2n a+i<2^64 -> w2n (plus a i)=w2n a+i.
Proof. intros B;rewrite numeric_add,N.mod_small by lia;reflexivity. Qed.
Definition width := hi-lo.
Definition tail n := hi-N.max lo n.
Definition potential a i :=
 tail (w2n a+i)+tail (w2n a+i-2^64)-tail (w2n a).
Lemma cap a i : potential a i <= width.
Proof. unfold potential,tail,width;lia. Qed.
Lemma decreases a i j : i<j -> j<2^64 -> mapped (plus a i) ->
 potential a j < potential a i.
Proof.
 intros A B M. unfold mapped in M. rewrite numeric_add in M. pose proof (word_span a).
 unfold potential,tail,lo,hi in *.
 destruct (N.lt_ge_cases (w2n a+i) (2^64)).
 - rewrite N.mod_small in M by lia;lia.
 - replace (w2n a+i) with ((w2n a+i-2^64)+1*2^64) in M by lia.
   rewrite N.Div0.mod_add,N.mod_small in M by lia;lia.
Qed.
Lemma can_proceed a i e : i<e -> e<2^64 -> mapped (plus a i) -> 0<potential a i.
Proof. intros H G K;pose proof (decreases _ _ _ H G K);lia. Qed.
Theorem contiguous_span : width=31104957928.
Proof. reflexivity. Qed.
