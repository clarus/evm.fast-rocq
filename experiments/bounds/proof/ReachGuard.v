From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body Loops.
Open Scope N_scope.
Local Open Scope fmap_scope.
(** Compare in the correct order. Rank zero means the first value in
    the order, including the most negative word for signed comparisons. *)
From Candidate Require Import Motion MotionProof.
Definition last := 18446744073709551615.
Definition index (signed:bool) (w:word 64) :=
 if signed then if 9223372036854775808 <=? w2n w
    then w2n w-9223372036854775808 else w2n w+9223372036854775808
 else w2n w.
Definition comparison (signed:bool) := if signed then Less else Lower.
Lemma span signed w : index signed w <= last.
Proof.
 pose proof (w2n_lt w) as A. change (w2n w < 18446744073709551616) in A.
 unfold last,index. destruct signed;[destruct (_ <=? _) eqn:T;apply N.leb_le in T || apply N.leb_gt in T|];lia.
Qed.
Lemma lt_index signed a b :
 word_cmp (comparison signed) a b = true -> index signed a < index signed b.
Proof.
 destruct signed;cbn [comparison word_cmp].
 - rewrite word_lt_Zs,Z.ltb_lt. unfold Zs,index.
   change (INT_MIN 64) with 9223372036854775808.
   change (dimword 64) with 18446744073709551616.
   destruct (_ <=? w2n a) eqn:A, (_ <=? w2n b) eqn:B;
     first [apply N.leb_le in A|apply N.leb_gt in A]; first [apply N.leb_le in B|apply N.leb_gt in B];lia.
 - rewrite word_lo_w2n. apply N.ltb_lt.
Qed.
Lemma advance signed w : index signed w < last ->
 index signed (word_add w (n2w 1)) = index signed w + 1.
Proof.
 pose proof (w2n_lt w) as A. unfold word_add,index,last. rewrite w2n_n2w.
 change (w2n (n2w 1:word 64)) with 1.
 change (dimword 64) with 18446744073709551616 in *.
 destruct (N.eq_dec (w2n w) 18446744073709551615) as [E|E].
 - rewrite E. destruct signed;[reflexivity|lia].
 - rewrite N.mod_small by lia. destruct signed;[|reflexivity].
   destruct (_ <=? w2n w) eqn:T, (_ <=? w2n w + 1) eqn:U;
    first [apply N.leb_le in T|apply N.leb_gt in T];first [apply N.leb_le in U|apply N.leb_gt in U];lia.
Qed.
Lemma retreat signed w : 0 < index signed w ->
 index signed (word_sub w (n2w 1)) + 1 = index signed w.
Proof.
 destruct (N.eq_dec (w2n w) 0) as [E|E].
 - rewrite <- (n2w_w2n w),E. destruct signed; [reflexivity|discriminate].
 - unfold index. rewrite word_sub_w2n.
   + change (w2n (n2w 1:word 64)) with 1. destruct signed;[|lia].
     destruct (_ <=? w2n w) eqn:T, (_ <=? w2n w - 1) eqn:U;
      first [apply N.leb_le in T|apply N.leb_gt in T];first [apply N.leb_le in U|apply N.leb_gt in U];lia.
   + rewrite word_ls_w2n. apply N.leb_le. change (w2n (n2w 1:word 64)) with 1;lia.
Qed.
Section Guard.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p : prog 64) (e z : exp 64).
Lemma test signed e z s : enabled (Cmp (comparison signed) e z) s ->
 exists a b, eval s e = Some (ValWord a) /\ eval s z = Some (ValWord b) /\
   index signed a < index signed b.
Proof.
 intros (w&H&T&_). cbn [eval] in H.
 destruct (eval s e) as [[[a]| | ]|],(eval s z) as [[[b]| | ]|];try discriminate.
 exists a,b. split;[reflexivity|]. split;[reflexivity|].
 destruct (word_cmp _ _ _) eqn:C;[exact (lt_index _ _ _ C)|].
 injection H as H. subst w. discriminate.
Qed.
Definition fixed p e :=
 match e with
 | panLang.Const _ => true
 | Var Local x => match motion unitUp x p with Some false => true | _ => false end
 | _ => false end.
Definition end_index signed p e s fallback :=
 if fixed p e then match eval s e with Some (Val (Word w)) => index signed w | _ => fallback end
 else fallback.
Lemma stable signed p e s a u r fallback :
 eval s e = Some (ValWord a) -> evaluate (p,dec_clock s) = (r,u) -> stays r ->
 end_index signed p e u fallback = end_index signed p e s fallback.
Proof.
 intros A B K. unfold end_index. destruct e;try reflexivity.
 destruct v;[|reflexivity]. cbn [fixed]. destruct (motion unitUp _ p) as [[|]|] eqn:M;try reflexivity.
 assert (R : returns r) by (destruct r as [[]|];try contradiction;exact I).
 destruct (sound unitUp _ p _ M a (dec_clock s) _ _ A B R) as [_ G].
 cbn [eval] in *. unfold has in G. rewrite G,A. reflexivity.
Qed.
End Guard.
