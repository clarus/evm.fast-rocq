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
From Candidate Require Import GasBilling.
Definition both a b := panSem.RStruct [valN (a/b);valN (a mod b)].
Definition choose a b := if a <? b then 0 else 64.
Section Invoke.
Context {F : Type}.
Definition returns (s : state 64 F) p k value :=
 forall r t, evaluate (p,s) = (r,t) ->
 clock s <= k + clock t /\
 (r = Some panSem.TimeOut \/ (r = Some (panSem.Return value) /\ clock s = k + clock t)).
Lemma declare s x p k n v :
 returns (put s x n) p k v -> returns s (Dec x One (lit n) p) k v.
Proof.
 intros A r t E. rewrite evaluate_unfold in E. cbn [evaluate_body eval lit] in E.
 destruct (bool_decide _) eqn:G.
 - destruct (evaluate (p,_)) as [z u] eqn:U. injection E as R T;subst r t. exact (A _ _ U).
 - exfalso. apply Bool.not_true_iff_false in G. apply G. apply bool_decide_spec;reflexivity.
Qed.
Lemma after_loop s a b : tracks s a b 64 0 0 -> a < 2^64 -> 0 < b <= 2^63 ->
 returns s divideRest 64 (both a b).
Proof.
 intros T A B res t E.
 change (evaluate (Seq (While dtest divideStep)
   (panLang.Return (panLang.RStruct [ref dq;ref dr])),s) = (res,t)) in E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E. rewrite fix_clock_evaluate in E.
 destruct (evaluate (While _ _,s)) as [r u] eqn:U.
 destruct (loop_correct _ _ _ _ _ _ _ _ T (start_div _ _ A B) U)
   as [L [D|[D [C (_&_&_&Q&R)]]]]; subst r.
 - injection E as X Z. subst. auto.
 - rewrite evaluate_unfold in E;cbn [evaluate_body eval ref OPT_MMAP] in E.
   rewrite Q,R in E.
   change ((Some (panSem.Return (both a b)),empty_locals u) = (res,t)) in E.
   injection E as X Z. subst res t. split;[exact L|right;auto].
Qed.
Lemma if_false s e (p : prog 64) : eval s e = Some (valN 0) ->
 evaluate (If e p Skip,s) = (None,s) :> option (result 64) * state 64 F.
Proof.
 intro A. rewrite evaluate_unfold. cbn [evaluate_body]. rewrite A.
 change (evaluate (Skip,s) = (None,s)). rewrite evaluate_unfold;reflexivity.
Qed.
Lemma eqz (s : state 64 F) x n : stores s x n -> 0 < n < 2^64 ->
 eval s (Cmp Equal (ref x) (lit 0)) = Some (valN 0).
Proof.
 intros X L. cbn [eval ref lit]. rewrite X. cbn [valN ValWord word_cmp].
 destruct (bool_decide _) eqn:G;[|reflexivity]. apply bool_decide_spec in G.
 apply (f_equal w2n) in G. rewrite !unword in G by lia. lia.
Qed.
Lemma lower (s : state 64 F) x y m n : stores s x m -> stores s y n ->
 m < 2^64 -> n < 2^64 ->
 eval s (Cmp Lower (ref x) (ref y)) = Some (valN (if m <? n then 1 else 0)).
Proof.
 intros X Y A B. cbn [eval ref]. rewrite X,Y. cbn [valN ValWord word_cmp].
 rewrite word_lo_w2n,!unword by lia. destruct (m <? n);reflexivity.
Qed.
Lemma bypass s e p q k v : eval s e = Some (valN 0) ->
 returns s q k v -> returns s (Seq (If e p Skip) q) k v.
Proof. intros E H r u G. rewrite (seq_done _ _ _ _ (if_false _ _ _ E)) in G. exact (H _ _ G). Qed.
Lemma immediate s e a b q :
 eval s e = Some (valN 1) -> stores s da a -> a<b ->
 returns s (Seq (If e (panLang.Return (panLang.RStruct [lit 0;ref da])) Skip) q) 0 (both a b).
Proof.
 intros K X E r t D. rewrite evaluate_unfold in D. cbn [evaluate_body] in D.
 rewrite fix_clock_evaluate, evaluate_unfold in D. cbn [evaluate_body] in D.
 rewrite K in D.
 change ((let '(z,u) := evaluate (panLang.Return (panLang.RStruct [lit 0;ref da]),s) in
       match z with None => evaluate (q,u) | _ => (z,u) end) = (r,t)) in D.
 rewrite evaluate_unfold in D. cbn [evaluate_body eval OPT_MMAP ref lit] in D.
 rewrite X in D. unfold both. rewrite N.div_small,N.mod_small by assumption.
 change ((Some (panSem.Return (panSem.RStruct [valN 0;valN a])),empty_locals s) = (r,t)) in D.
 injection D as R T. subst r t. split;[cbn [clock empty_locals set_locals];lia|right;split;reflexivity].
Qed.
Theorem udivmod_correct (s : state 64 F) a b :
 stores s da a -> stores s db b -> a < 2^64 -> 0 < b <= 2^63 ->
 returns s (routine guestFn_udivmod) (choose a b) (both a b).
Proof.
 intros X Y A B.
 cbn [routine guestFn_udivmod body].
 eapply bypass. exact (eqz _ _ _ Y ltac:(lia)).
 unfold choose. pose proof (lower _ _ _ _ _ X Y A ltac:(lia)) as K.
 destruct (a <? b) eqn:E.
 - apply immediate; [exact K|exact X|apply N.ltb_lt;exact E].
 - apply bypass;[exact K|].
   apply declare,declare,declare. apply after_loop;[|exact A|exact B].
   unfold tracks. repeat split;
   repeat first [apply update_self | apply update_keep;[discriminate|] | assumption].
Qed.
End Invoke.
Print Assumptions udivmod_correct.
