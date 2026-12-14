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
Section Standard.
Context {F : Type}.
Theorem counted (d:@Detector F) env e p b :
 correct d -> @Cost F env p b ->
 forall s n, code s=env -> d e p s = Some n ->
 clock s <= n*(1+b)+clock (snd (evaluate (While e p,s))).
Proof.
 intros D C s n H G.
 set (R := fun u => match d e p u with Some k => k | _ => 0 end).
 assert (K : pays e p (fun u => code u=env /\ exists k, d e p u=Some k)
   (fun u => R u*(1+b))).
 { apply (ranked env);[assumption|intros u [A _];exact A| |].
   - intros u [_ [k J]] T. unfold R. rewrite J. exact (proj1 (D _ _ _ _ T J)).
   - intros u r v [A [k U]] E M T. destruct (proj2 (D _ _ _ _ E U) _ _ M T) as (l&L&Y).
     split;[split;[exact (same_code env _ _ _ _ M A)|eauto]|]. unfold R. rewrite L,U;exact Y. }
 pose proof (Loops.loop_budget _ _ _ _ K s (conj H (ex_intro _ _ G))) as A.
 unfold R in A; rewrite G in A. exact A.
Qed.
Lemma after x n env p q a b :
 @Under F x n env p a -> @Cost F env q b -> @Under F x n env (Seq p q) (a+b).
Proof.
 intros A B s C H. specialize (A _ C H). rewrite evaluate_unfold;cbn [evaluate_body].
 rewrite fix_clock_evaluate. destruct (evaluate (p,s)) as [[r|] u] eqn:E;cbn [snd] in A.
 - cbn [snd];lia.
 - specialize (B u (same_code _ _ _ _ _ E C));lia.
Qed.
Definition lenName := strlit "len".
Definition copyBody :=
 match routine guestFn_input_blob with
 | Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ p) _)))))) => p
 | _ => Skip end.
Definition copyTest : exp 64 := Cmp Lower (Var Local ix) (Var Local lenName).
Lemma detection s : @grouped F copyTest copyBody s =
 offer false ix (Var Local lenName) (n2w 8) copyBody s.
Proof. reflexivity. Qed.
Lemma free_copy env : @Cost F env copyBody 0.
Proof.
 change (@Cost F env copyBody (0+(0+0))). apply compose;[apply zero_cost;exact I|].
 apply compose;apply zero_cost;exact I.
Qed.
Theorem copy_bound env n : n<=1073741808 ->
 @Under F lenName n env (While copyTest copyBody) ((n+7)/8).
Proof.
 intros B s H T. unfold number in T.
 destruct (FLOOKUP (locals s) lenName) as [[[w]| | ]|] eqn:V.
 2,3,4: rewrite evaluate_unfold;cbn [evaluate_body copyTest eval];rewrite V;
    destruct (FLOOKUP (locals s) ix) as [[[z]| | ]|];cbn [snd];try lia.
 pose proof (counted _ _ copyTest _ _ grouped_sound (free_copy env) s) as K.
 assert (D : limit copyBody (Var Local lenName) s = w2n w).
 { change (match FLOOKUP (locals s) lenName with
     Some (Val (Word z)) => w2n z | _ => last end = w2n w). rewrite V;reflexivity. }
 assert (G : fits false (start ix s) (w2n w) 8=true).
 { unfold fits,last. rewrite !Bool.andb_true_iff,N.ltb_lt,N.leb_le. repeat split;lia. }
 rewrite detection in K. unfold offer in K. rewrite D in K.
 change (w2n (n2w 8:word 64)) with 8 in K. rewrite G in K.
 specialize (K _ H eq_refl). unfold units,endpoint in K.
 eapply N.le_trans;[exact K|]. apply N.add_le_mono_r. rewrite N.mul_1_r.
 apply N.div_le_mono;lia.
Qed.
End Standard.
