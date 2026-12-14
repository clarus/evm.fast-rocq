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
From Candidate.Round Require Import Mapped WordData Under Contract Invoke Iteration NormalBits.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
From Galette.cakeml.semantics Require Import ast.
Import asm panLang.
Definition x := strlit "x".
Definition count := strlit "s".
Definition and_e s a b w z : gives s a w -> gives s b z ->
 gives s (Op And [a;b]) (word_and w z).
Proof.
 intros A B. unfold gives in A,B;unfold gives;cbn [eval OPT_MMAP]. rewrite A,B.
 change (Some (V (word_and w (word_and z (word_1comp (W 0)))))=Some (V (word_and w z))).
 change (word_1comp (W 0)) with (@word_T 64) .
 rewrite (proj1 (proj2 (WORD_AND_CLAUSES _)));reflexivity.
Qed.
Lemma shift_e s a b w k : gives s a w -> gives s b (W k) -> k<64 ->
 gives s (panLang.Shift Lsl a b) (word_lsl w k).
Proof.
 intros A B K. unfold gives in A,B;unfold gives;cbn [eval]. rewrite A,B.
 cbn [V ValWord]. unfold wordLang.word_sh. change (dimindex 64) with 64.
 rewrite natural by lia. rewrite (proj2 (N.leb_gt 64 k)) by lia.
 rewrite Bool.andb_false_r;reflexivity.
Qed.
Lemma shift_pow n k : k<64 -> word_lsl (W n) k=W (n*2^k).
Proof.
 intros K;unfold W;rewrite word_lsl_n2w. change (dimindex 64-1) with 63.
 rewrite (proj2 (N.ltb_ge _ _)) by lia;reflexivity.
Qed.
Definition guard k := Cmp Equal (Op And [ref x;lit (mask k)]) (lit 0).
Definition inc k := Assign Local count (Op Add [ref count;lit k]).
Definition adjust k := Assign Local x (panLang.Shift Lsl (ref x) (lit k)).
Definition advance (last:bool) k := If (guard k)
 (if last then inc k else Seq (inc k) (adjust k)) Skip.
Definition tight n j k := j<=32-k /\ 2^(32-k)<=n*2^j<2^32.
Definition range origin n k (last:bool) s := still origin s /\ exists j,has count (W j) s /\ tight n j k /\
 (last=false -> has x (W (n*2^j)) s).
Lemma gate s n k : k<=32 -> 0<n<2^32 -> has x (W n) s ->
 Contract.test s (guard k) (n<?2^(32-k)).
Proof.
 intros K A H. pose proof (mask_bound k K) as B.
 pose proof (WordData.compare s Equal _ _ _ _
   (and_e _ _ _ _ _ (WordData.var _ _ _ H) (lit_ok s (mask k))) (lit_ok s 0)) as D.
 rewrite eqw,and_number,!natural in D by lia. rewrite masked in D by assumption;exact D.
Qed.
Lemma narrow n j k : 0<k<=16 -> tight n j (2*k) -> n*2^j<2^(32-k) -> tight n (j+k) k.
Proof.
 intros K [L [D U]] H. unfold tight. rewrite N.pow_add_r,N.mul_assoc.
 assert (A:2^(32-k)*2^k=2^32) by (rewrite <- N.pow_add_r;f_equal;lia).
 assert (B:2^(32-2*k)*2^k=2^(32-k)) by (rewrite <- N.pow_add_r;f_equal;lia).
 assert (C:0<2^k) by (pose proof (N.pow_nonzero 2 k ltac:(discriminate));lia).
 split;[lia|]. split;[rewrite <- B;apply N.mul_le_mono_r;assumption|rewrite <- A at 1;apply N.mul_lt_mono_pos_r;assumption].
Qed.
Lemma one k n origin s last (R:Result) :
 0<k<=16 -> range origin n (2*k) false s ->
 cert s (advance last k) 0 (range origin n k last) R.
Proof.
 intros K (S&j&H&P&X);specialize (X eq_refl).
 assert (B:0<n*2^j<2^32).
 { destruct P as [_ [L U]]. pose proof (N.pow_nonzero 2 (32-2*k) ltac:(discriminate));lia. }
 unfold advance. eapply Contract.choose;[apply gate;[lia|exact B|exact X]| |].
 - intros D;apply N.ltb_lt in D. pose proof (narrow _ _ _ K P D) as T.
   pose proof (add_n _ _ _ _ _ (WordData.var _ _ _ H) (lit_ok s k)) as A.
   destruct last.
   + eapply Invoke.assign;[exact A|]. split;[exact S|]. exists (j+k);split;[apply WordData.local|split;[assumption|discriminate]].
   + eapply write_local;[exact A|].
     eapply Invoke.assign with (a:=V (W (n*2^(j+k)))).
     * rewrite N.pow_add_r,N.mul_assoc,<- shift_pow by lia.
       apply shift_e;[apply WordData.var,fresh_scope;[discriminate|assumption]|apply lit_ok|lia].
     * split;[exact S|]. exists (j+k);split;[apply fresh_scope;[discriminate|apply WordData.local]|].
       split;[assumption|intros;apply WordData.local].
 - intros D;apply N.ltb_ge in D. apply Contract.skip. split;[exact S|]. exists j;split;[exact H|].
   split;[unfold tight in *;lia|intros;exact X].
Qed.
