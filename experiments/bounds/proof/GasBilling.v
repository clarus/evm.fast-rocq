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
From Candidate Require Import Loops Recursion.
From Candidate Require Import Division.
From Galette.HOL.src.integer Require Import integer_word.
Open Scope N_scope.
Definition divideRest :=
 match routine guestFn_udivmod with Seq _ (Seq _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ p)))) => p | _ => Skip end.
Definition divideStep := match divideRest with Seq (While _ p) _ => p | _ => Skip end.
Definition da := strlit "a".
Definition db := strlit "b".
Definition dq := strlit "q".
Definition dr := strlit "r".
Definition di := strlit "i".
Definition valN n := @ValWord 64 (n2w n).
Definition ref x := Var Local x : exp 64.
Definition lit x := panLang.Const (n2w x) : exp 64.
Definition dtest := Cmp Less (lit 0) (ref di).
Definition remExp :=
 Op Or [panLang.Shift ast.Lsl (ref dr) (lit 1);
      Op And [panLang.Shift ast.Lsr (ref da) (ref di);lit 1]].
Definition quotExp := Op Or [ref dq;panLang.Shift ast.Lsl (lit 1) (ref di)].
Definition subtractRem :=
 Seq (Assign Local dr (Op Sub [ref dr;ref db])) (Assign Local dq quotExp).
Definition branchRem := If (Cmp NotLower (ref dr) (ref db)) subtractRem Skip.
Lemma actual_step :
 divideStep = Seq (Assign Local di (Op Sub [ref di;lit 1]))
  (Seq (Assign Local dr remExp) branchRem).
Proof. reflexivity. Qed.

Section Run.
Context {F : Type}.
Definition stores (s : state 64 F) x n := FLOOKUP (locals s) x = Some (valN n).
Definition put (s : state 64 F) x n := set_var x (valN n) s.
Definition tracks s a b i q r :=
 stores s da a /\ stores s db b /\ stores s di i /\ stores s dq q /\ stores s dr r.
Lemma update_self s x n : stores (put s x n) x n.
Proof. unfold stores,put. cbn [set_var locals set_locals]. rewrite FLOOKUP_UPDATE. destruct (decide (x=x));congruence. Qed.
Lemma update_keep s x y n m : x<>y -> stores s y m -> stores (put s x n) y m.
Proof. unfold stores,put. cbn [set_var locals set_locals]. rewrite FLOOKUP_UPDATE. destruct (decide (x=y));congruence. Qed.
Lemma assign_exact s x e m n : stores s x m -> eval s e = Some (valN n) ->
 evaluate (Assign Local x e,s) = (None,put s x n).
Proof.
 intros A B. rewrite evaluate_unfold. cbn [evaluate_body]. rewrite B.
 rewrite (proj1 (is_valid_value_simps _ _ _)), A. unfold bool_decide. destruct (decide _) as [|D]; [reflexivity|exfalso;apply D;reflexivity].
Qed.
Lemma seq_done p q (s u : state 64 F) :
 evaluate (p,s) = (None,u) -> evaluate (Seq p q,s) = evaluate (q,u).
Proof. intro H. rewrite evaluate_unfold. cbn [evaluate_body]. rewrite fix_clock_evaluate,H. reflexivity. Qed.
Lemma eval_rem s a b j q r : tracks s a b j q r -> DInv a b (N.succ j) q r ->
 eval s remExp = Some (valN (twice a j r)).
Proof.
 intros (A&_&J&_&R) H. unfold stores in *. cbn [remExp ref lit eval OPT_MMAP].
 rewrite A,J,R. cbn [valN ValWord wordLang.word_sh].
 assert (L : j < 64) by (destruct H;lia).
 rewrite (unword j) by lia. unfold wordLang.word_sh. change (dimindex 64) with 64.
 rewrite (proj2 (N.leb_gt 64 j)) by lia. rewrite !Bool.andb_false_r.
 change (Some (ValWord (word_or (word_lsl (n2w r) 1)
    (word_or (word_and (word_lsr (n2w a) j) (word_and (n2w 1) (word_1comp (n2w 0)))) (n2w 0)))) = Some (valN (twice a j r))).
 assert (O : word_and (n2w 1 : word 64) (word_1comp (n2w 0)) = n2w 1) by (apply word_eq_w2n;reflexivity). rewrite O.
 rewrite (proj1 (proj2 (proj2 (proj2 (WORD_OR_CLAUSES _))))), (twice_exact _ _ _ _ _ H).
 reflexivity.
Qed.
Lemma eval_quot s a b j q r : stores s di j -> stores s dq q ->
 DInv a b (N.succ j) q r -> eval s quotExp = Some (valN (q+2^j)).
Proof.
 intros J Q H. unfold stores in *. cbn [quotExp ref lit eval OPT_MMAP].
 rewrite J,Q. cbn [valN ValWord wordLang.word_sh].
 assert (L : j < 64) by (destruct H;lia).
 rewrite (unword j) by lia. unfold wordLang.word_sh. change (dimindex 64) with 64.
 rewrite (proj2 (N.leb_gt 64 j)) by lia. rewrite !Bool.andb_false_r.
 change (Some (ValWord (word_or (n2w q)
    (word_or (word_lsl (n2w 1) j) (n2w 0)))) = Some (valN (q+2^j))).
 rewrite (proj1 (proj2 (proj2 (proj2 (WORD_OR_CLAUSES _))))), (quotient_exact _ _ _ _ _ H).
 reflexivity.
Qed.
Ltac rebuild :=
 unfold tracks; repeat split;
 repeat first [apply update_self | apply update_keep;[discriminate|] | assumption].
Lemma branch_result s a b j q r :
 tracks s a b j q (twice a j r) -> DInv a b (N.succ j) q r ->
 exists u q' r', evaluate (branchRem,s) = (None,u) /\ clock u = clock s /\
 tracks u a b j q' r' /\ DInv a b j q' r'.
Proof.
 intros (A&B&J&Q&R) H. destruct (next_div _ _ _ _ _ H) as [L G].
 assert (M : b < 2^64) by (destruct H as (_&_&M&_);lia).
 assert (K : eval s (Cmp NotLower (ref dr) (ref db)) =
    Some (valN (if twice a j r <? b then 0 else 1))).
 { cbn [eval ref]. rewrite R,B. cbn [valN ValWord word_cmp].
   rewrite word_lo_w2n,!unword by lia. destruct (_ <? _);reflexivity. }
 unfold branchRem. rewrite evaluate_unfold. cbn [evaluate_body]. rewrite K.
 destruct (twice a j r <? b) eqn:E.
 - exists s,q,(twice a j r). split; [change (evaluate (Skip,s) = (None,s));rewrite evaluate_unfold;reflexivity|].
   split; [reflexivity|]. split;[rebuild|exact G].
 - apply N.ltb_ge in E. change (exists u q' r', evaluate (subtractRem,s) = (None,u) /\ clock u = clock s /\ tracks u a b j q' r' /\ DInv a b j q' r').
   set (v:=twice a j r-b).
   assert (T : eval s (Op Sub [ref dr;ref db]) = Some (valN v)).
   { cbn [eval OPT_MMAP ref]. rewrite R,B.
     change (Some (ValWord (word_sub (n2w (twice a j r)) (n2w b))) = Some (valN v)).
     rewrite minus_exact by exact E. reflexivity. }
   assert (U : stores (put s dr v) dq q) by (apply update_keep;[discriminate|assumption]).
   assert (I : stores (put s dr v) di j) by (apply update_keep;[discriminate|assumption]).
   unfold subtractRem. rewrite (seq_done _ _ _ _ (assign_exact _ _ _ _ _ R T)).
   rewrite (assign_exact _ _ _ _ _ U (eval_quot _ _ _ _ _ _ I U H)).
   exists (put (put s dr v) dq (q+2^j)), (q+2^j),v.
   split;[reflexivity|]. split;[reflexivity|]. split;[rebuild|exact G].
Qed.
Lemma step_exact s a b j q r :
 tracks s a b (N.succ j) q r -> DInv a b (N.succ j) q r ->
 exists u q' r', evaluate (divideStep,s) = (None,u) /\ clock u = clock s /\
 tracks u a b j q' r' /\ DInv a b j q' r'.
Proof.
 intros (A&B&J&Q&R) H.
 assert (D : eval s (Op Sub [ref di;lit 1]) = Some (valN j)).
 { cbn [eval OPT_MMAP ref lit]. rewrite J.
   change (Some (ValWord (word_sub (n2w (N.succ j)) (n2w 1))) = Some (valN j)).
   rewrite minus_exact by lia. replace (N.succ j - 1) with j by lia. reflexivity. }
 assert (T : tracks (put s di j) a b j q r) by rebuild.
 rewrite actual_step,(seq_done _ _ _ _ (assign_exact _ _ _ _ _ J D)).
 rewrite (seq_done _ _ _ _ (assign_exact _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 T))))
    (eval_rem _ _ _ _ _ _ T H))).
 refine (branch_result (put (put s di j) dr (twice a j r)) _ _ _ _ _ _ H). rebuild.
Qed.
Lemma dtest_ok s i : i <= 64 -> stores s di i ->
 eval s dtest = Some (valN (if 0 <? i then 1 else 0)).
Proof.
 intros M A. cbn [dtest ref lit eval]. rewrite A. cbn [valN ValWord word_cmp].
 rewrite word_lt_Z,!w2i_n2w_pos by (change (words.INT_MIN 64) with (2^63); lia).
 destruct (Z.ltb_spec (Z.of_N 0) (Z.of_N i)), (N.ltb_spec 0 i); try lia; reflexivity.
Qed.
Definition info a b i (s : state 64 F) res t :=
 clock s <= i + clock t /\
 (res = Some (@panSem.TimeOut 64) \/
 (res = None /\ clock s = i+clock t /\ tracks t a b 0 (a/b) (a mod b))).
Lemma loop_correct s a b i q r res t :
 tracks s a b i q r -> DInv a b i q r ->
 evaluate (While dtest divideStep,s) = (res,t) -> info a b i s res t.
Proof.
 revert s q r. induction i as [|j IH] using N.peano_ind;
 intros s q r P H E; pose proof (proj1 H) as L;
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
 rewrite (dtest_ok _ _ L (proj1 (proj2 (proj2 P)))) in E.
 - change ((None,s) = (res,t)) in E. injection E as R T. subst res t.
   destruct (finished _ _ _ _ H) as [-> ->]. unfold info. split;[lia|right; split;[reflexivity|split;[lia|assumption]]].
 - rewrite (proj2 (N.ltb_lt 0 (N.succ j))) in E by lia.
   change ((if clock s =? 0 then (Some panSem.TimeOut,empty_locals s) else
       let '(z,u) := fix_clock (dec_clock s) (evaluate (divideStep,dec_clock s)) in
       match z with Some panSem.Continue | None => evaluate (While dtest divideStep,u)
       | Some panSem.Break => (None,u) | _ => (z,u) end) = (res,t)) in E.
   destruct (clock s =? 0) eqn:Z.
   + injection E as R T. subst res t. apply N.eqb_eq in Z. unfold info. split;[lia|auto].
   + rewrite fix_clock_evaluate in E.
     destruct (step_exact (dec_clock s) _ _ _ _ _ P H) as (u&q'&r'&G&C&T&D).
     rewrite G in E. destruct (IH u q' r' T D E) as [B K].
     apply N.eqb_neq in Z. cbn [clock dec_clock set_clock] in C.
     unfold info. split; [lia|]. destruct K as [K|[K [M Y]]]; [auto|].
     right; split;[exact K|split;[lia|assumption]].
Qed.
End Run.
Print Assumptions loop_correct.
