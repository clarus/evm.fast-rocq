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
From Candidate.Round Require Import Mapped Progress Affine Access PairInput Halve Merkle TreeReturn.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.cakeml.semantics Require Import ast.
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition off := strlit "off".
Definition width := strlit "size".
Definition count := strlit "cnt".
Definition counter := strlit "k".
Definition more_chunks := Cmp Lower (ref off) (ref lim).
Definition advance :=
 Seq (Assign Local off (Op Add [ref off;ref width]))
   (Seq (Assign Local width (panLang.Shift Lsl (ref width) (lit 2)))
    (Assign Local counter (Op Add [ref counter;lit 1]))).
Definition data s i a z n :=
 stores s counter i /\ stores s off a /\ stores s width z /\ stores s lim n.
Lemma next s i a z n : data s i a z n -> z<2^64 ->
 exists t,evaluate (advance,s)=(None,t) /\ data t (i+1) (a+z) (z*4) n.
Proof.
 intros (I&A&Z&N) B.
 assert (X : eval s (Op Add [ref off;ref width])=Some (valN (a+z))).
 { apply sum_eval. exists (n2w a),(n2w z);split;[exact A|split;[exact Z|]].
   rewrite word_add_n2w;reflexivity. }
 unfold advance. rewrite (seq_done _ _ _ _ (assign_exact _ _ _ _ _ A X)).
 pose proof (update_keep s off width (a+z) z ltac:(discriminate) Z) as W.
 assert (V:eval (put s off (a+z)) (panLang.Shift Lsl (ref width) (lit 2)) =
   Some (valN (z*4))).
 { unfold stores in W;cbn [eval ref lit]. rewrite W.
   change (Some (valN (w2n (n2w z:word 64)*4))=Some (valN (z*4))).
   rewrite w2n_n2w. change (dimword 64) with (2^64). rewrite N.mod_small by lia. reflexivity. }
 rewrite (seq_done _ _ _ _ (assign_exact _ _ _ _ _ W V)).
 set (m:=put (put s off (a+z)) width (z*4)).
 assert (J:stores m counter i).
 { unfold m. repeat (apply update_keep;[discriminate|]);assumption. }
 assert (Y:eval m (Op Add [ref counter;lit 1])=Some (valN (i+1))).
 { apply sum_eval. exists (n2w i),(n2w 1);split;[exact J|split;[reflexivity|]].
   rewrite word_add_n2w;reflexivity. }
 exists (put m counter (i+1)). split;[exact (assign_exact _ _ _ _ _ J Y)|].
 unfold data,m. repeat split;
 repeat first [apply update_self|apply update_keep;[discriminate|]|assumption].
Qed.
Definition choose := If (Cmp Lower (ref width) (ref count)) (Assign Local count (ref width)) Skip.
Definition trim x y :=
 Dec count One (Op Sub [ref lim;ref off])
 (Seq choose (Seq (Call (Some (None,None)) treeName [x;ref count;ref width;y]) advance)).
Lemma choose_count s i a z n : data s i a z n -> a<n -> n<2^64 -> z<2^64 ->
 exists t,evaluate (choose,put s count (n-a))=(None,t) /\
  data t i a z n /\ stores t count (N.min z (n-a)).
Proof.
 intros (I&A&Z&N) L U B.
 pose proof (update_keep s count width (n-a) z ltac:(discriminate) Z) as W.
 pose proof (update_self s count (n-a)) as C.
 assert (K : eval (put s count (n-a)) (Cmp Lower (ref width) (ref count))=
   Some (valN (if z<?n-a then 1 else 0))).
 { unfold stores in W,C. cbn [eval ref]. rewrite W,C. cbn [valN ValWord word_cmp].
   rewrite word_lo_w2n,!w2n_n2w. change (dimword 64) with (2^64).
   rewrite !N.mod_small by lia;destruct (z<?n-a);reflexivity. }
 unfold choose. rewrite evaluate_unfold;cbn [evaluate_body]. rewrite K.
 destruct (z<?n-a) eqn:E.
 - apply N.ltb_lt in E. rewrite N.min_l by lia.
   exists (put (put s count (n-a)) count z).
   split;[exact (assign_exact _ _ (ref width) _ _ C W)|].
   unfold data. repeat split;repeat first [apply update_self|apply update_keep;[discriminate|]|assumption].
 - apply N.ltb_ge in E. rewrite N.min_r by lia.
   exists (put s count (n-a)). split;[|unfold data;repeat split;repeat first [apply update_self|apply update_keep;[discriminate|]|assumption]].
   change (evaluate (Skip,put s count (n-a))=(None,put s count (n-a))).
   rewrite evaluate_unfold;reflexivity.
Qed.
Lemma subtraction s i a z n : data s i a z n -> a<n -> n<2^64 ->
 eval s (Op Sub [ref lim;ref off])=Some (valN (n-a)).
Proof.
 intros (_&A&_&N) L U. unfold stores in A,N. cbn [eval ref OPT_MMAP]. rewrite N,A.
 change (Some (ValWord (word_sub (n2w n) (n2w a)))=Some (valN (n-a)) :> option (v 64)).
 unfold valN. f_equal. f_equal. apply word_eq_w2n.
 rewrite word_sub_w2n.
 - rewrite !w2n_n2w. change (dimword 64) with (2^64). rewrite !N.mod_small by lia;reflexivity.
 - rewrite word_ls_w2n,!w2n_n2w. change (dimword 64) with (2^64).
   rewrite !N.mod_small by lia. apply N.leb_le;lia.
Qed.

Lemma carry s t i a z n : data s i a z n -> data (set_locals (locals s) t) i a z n.
Proof. exact (fun H=>H). Qed.
Lemma complete x y i a z n s r u :
 proper s -> data s i a z n -> a<n -> n<2^64 -> z<2^64 ->
 evaluate (trim x y,s)=(r,u) -> Motion.returns r ->
 r=None /\ data u (i+1) (a+z) (z*4) n /\ N.min z (n-a)<>2^30.
Proof.
 intros P D L U B E R. pose proof (subtraction _ _ _ _ _ D L U) as O.
 destruct (choose_count _ _ _ _ _ D L U B) as (t&K&T&C).
 pose proof (proj1 (MotionProof.sound unitUp counter (trim x y) true eq_refl (n2w i) s r u (proj1 D) E R)) as D0.
 unfold trim in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite O in E. destruct (bool_decide _);[|injection E as V Y;subst;contradiction].
 change ((let '(r',s') := evaluate (Seq choose (Seq (Call (Some (None,None)) treeName
    [x;ref count;ref width;y]) advance),put s count (n-a)) in
    (r',set_locals (res_var (locals s') (count,FLOOKUP (locals s) count)) s'))=(r,u)) in E.
 rewrite (seq_done _ _ _ _ K) in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (Call _ _ _,t)) as [r' m] eqn:G.
 assert (V:stays r').
 { destruct r' as [res|];[injection E as J H;congruence|exact I]. }
 pose proof (proper_end _ _ _ _ K P) as H.
 pose proof (proj1 (TreeReturn.invoke _ _ _ _ _ _ _ H G V)) as O1.
 destruct (if_returns _ _ _ _ _ H G V) as (args&q&loc&ret&v&w&_&_&_&J&F).
 subst r' m. cbn beta iota in E.
 destruct (next _ _ _ _ _ (carry _ w _ _ _ _ T) B) as (t'&A&(X1&X2&X3&X4)).
 rewrite A in E. injection E as J F;subst r u.
 split;[reflexivity|]. split.
 - unfold data. repeat split;apply after_scope;[discriminate|exact X1|discriminate|exact X2|discriminate|exact X3|discriminate|exact X4].
 - intro M. apply O1. unfold cold. rewrite <- M. exact C.
Qed.
