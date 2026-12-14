From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import MotionProof BufferCost DynCost InferPrice PhaseTable ParseCost.
From Candidate Require Import LogicShell KeccakInit.
From Candidate Require Import MainCost PrefixCost ParseBreak.
From Candidate Require Import BeforeMain GenericCall.
From Candidate Require Import OffsetCheck InputGuard.
From Candidate Require Import OffsetCall FixedPass FixedTable.
From Galette.cakeml.semantics Require Import ast.
Import panLang.
Definition pack a b c d : exp 64 :=
 Op Or [LoadByte a;panLang.Shift Lsl (LoadByte b) (panLang.Const (n2w 8));
        panLang.Shift Lsl (LoadByte c) (panLang.Const (n2w 16));
        panLang.Shift Lsl (LoadByte d) (panLang.Const (n2w 24))].
Lemma disjoin (a b:word 64) : w2n a < 2^32 -> w2n b < 2^32 -> w2n (word_or a b) < 2^32.
Proof.
 intros A B. unfold word_or. rewrite w2n_n2w.
 eapply N.le_lt_trans;[apply N.mod_le;discriminate|].
 destruct (N.eq_dec (w2n a) 0) as [E|E];[rewrite E,N.lor_0_l;assumption|].
 destruct (N.eq_dec (w2n b) 0) as [G|G];[rewrite G,N.lor_0_r;assumption|].
 apply N.log2_lt_pow2 in A,B;try lia.
 destruct (N.eq_dec (N.lor (w2n a) (w2n b)) 0) as [Y|Y];[lia|]. apply N.log2_lt_pow2;[lia|].
 rewrite N.log2_lor;lia.
Qed.
Lemma widen_byte (w:word 8) : w2n (w2w w:word 64) < 256.
Proof.
 unfold w2w. rewrite w2n_n2w. eapply N.le_lt_trans;[apply N.mod_le;discriminate|].
 exact (w2n_lt w).
Qed.
Lemma shifted (w:word 64) n : w2n w<256 -> n<=24 -> w2n (word_lsl w n)<2^32.
Proof.
 intros W H. unfold word_lsl. destruct (_ <? _);[reflexivity|].
 rewrite w2n_n2w. eapply N.le_lt_trans;[apply N.mod_le;discriminate|].
 pose proof (N.pow_le_mono_r 2 n 24 ltac:(lia) H);nia.
Qed.
Section Read.
Context {F : Type}.
Implicit Types (s:state 64 F) (e:exp 64).
Lemma byte_result s e v : eval s (LoadByte e)=Some v ->
 exists w, v=ValWord w /\ w2n w<256.
Proof.
 cbn [eval]. destruct (eval s e) as [[[z]| | ]|];try discriminate.
 destruct (mem_load_byte _ _ _ _) as [b|];[|discriminate].
 intro H;injection H as H;subst. eexists;split;[reflexivity|apply widen_byte].
Qed.
Definition small s e := forall v, eval s e=Some v -> exists w,v=ValWord w /\ w2n w<256.
Lemma four s a b c d v : small s a -> small s b -> small s c -> small s d ->
 eval s (Op Or [a;panLang.Shift Lsl b (panLang.Const (n2w 8));
        panLang.Shift Lsl c (panLang.Const (n2w 16));
        panLang.Shift Lsl d (panLang.Const (n2w 24))]) = Some v ->
 exists w, v=ValWord w /\ w2n w<2^32.
Proof.
 intros A B C D H. unfold small in *. cbn [eval OPT_MMAP] in H.
 destruct (eval s a) as [va|];[|discriminate H]. destruct (A _ eq_refl) as (x&->&X).
 destruct (eval s b) as [vb|];[|discriminate H]. destruct (B _ eq_refl) as (y&->&Y).
 destruct (eval s c) as [vc|];[|discriminate H]. destruct (C _ eq_refl) as (z&->&Z).
 destruct (eval s d) as [vd|];[|discriminate H]. destruct (D _ eq_refl) as (t&->&T).
 change (Some (ValWord (word_or x (word_or (word_lsl y 8) (word_or (word_lsl z 16)
              (word_or (word_lsl t 24) (n2w 0))))))=Some v) in H.
 injection H as H;subst. eexists;split;[reflexivity|].
 repeat apply disjoin; first [apply shifted;lia|lia|reflexivity].
Qed.
Lemma packed s a b c d v : eval s (pack a b c d)=Some v ->
 exists w, v=ValWord w /\ w2n w<2^32.
Proof. apply four;unfold small;apply byte_result. Qed.
End Read.
