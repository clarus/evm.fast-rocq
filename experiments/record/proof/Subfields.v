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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration Guards Affine Access Buffers PairInput BlockRead Requirement Payload DeferredRead Static SliceScan FixedBytes CheckCode MoreCode Carried TableCost.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma store x a b : Carried.keeps x (Store a b).
Proof.
 intros s t E. unfold Frame.same. destruct (word_store a b _ _ _ E) as [_ [-> _]];reflexivity.
Qed.
Lemma no_raise x e z : Carried.keeps x (Raise e z).
Proof.
 intros s t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (FLOOKUP _ _),(eval s z);try discriminate E. destruct (_ && _)%bool;discriminate E.
Qed.
Lemma loop x i e p : motion unitUp i p=Some true -> Carried.keeps x p ->
 Carried.keeps x (While (Cmp Lower (ref i) e) p).
Proof.
 intros M A s t E. remember (clock s) as k eqn:J;revert s J E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s (Cmp _ _ _)) as [[[w]| | ]|] eqn:G;try discriminate E.
 destruct (negb _) eqn:B;[|injection E as U;subst t;reflexivity].
 destruct (clock s=?0) eqn:X;[discriminate E|]. rewrite fix_clock_evaluate in E.
 assert (P:enabled (Cmp Lower (ref i) e) s) by (exists w;auto).
 destruct (ReachGuard.test false _ _ _ P) as (z&v&Y&_).
 change (has i z s) in Y. destruct (evaluate (p,dec_clock s)) as [r u] eqn:F.
 pose proof (proj1 (MotionProof.sound _ _ _ _ M _ (dec_clock s) _ _ Y F
   ltac:(destruct r as [[]|];try discriminate E;exact I))) as U;subst r.
 pose proof (evaluate_clock _ _ _ _ F) as D. cbn [dec_clock clock set_clock] in D.
 apply N.eqb_neq in X.
 exact (eq_trans (IH (clock u) ltac:(lia) u eq_refl E)
   (A (dec_clock s) u F)).
Qed.
Ltac keep :=
 first [Carried.conserve|apply store|apply no_raise|
 apply TableCost.if_keep;keep|
 apply Carried.called;[discriminate|keep]|apply Carried.declared;[discriminate|keep]|
 apply Carried.seq;keep|apply loop;[reflexivity|keep]].
Definition base f := RField 0 (ref f).
Definition cell f i k := Op Add [base f;Panop Mul [ref i;lit k]].
Lemma stable f p s t : Carried.keeps f p -> evaluate (p,s)=(None,t) ->
 eval t (base f)=eval s (base f).
Proof.
 intros A E;cbn [base ref eval];rewrite (A _ _ E);reflexivity.
Qed.
Lemma advance f i p y d : Carried.keeps f p -> motion unitUp i p=Some true ->
 (forall s w, eval s y=Some (ValWord w) -> exists z,has i z s) ->
 shifts p y d ->
 shifts p (Op Add [base f;y]) d.
Proof.
 intros A M J T s w H r t E R.
 apply sum_eval in H as (x&v&X&V0&->). destruct (J _ _ V0) as (z&Z).
 pose proof (proj1 (MotionProof.sound _ _ _ _ M _ _ _ _ Z E
   ltac:(destruct r as [[]|];try contradiction;exact I))) as K;subst r.
 apply sum_eval. eexists; eexists;split;[rewrite (stable _ _ _ _ A E);exact X|].
 split;[exact (T _ _ V0 _ _ E R)|symmetry;apply WORD_ADD_ASSOC].
Qed.
Lemma moves f i p k : Carried.keeps f p -> motion unitUp i p=Some true -> shifts p (cell f i k) k.
Proof.
 intros A M. eapply advance;[exact A|exact M| |].
 - intros s w H;apply mul_eval in H as (z&Z&_);exists z;exact Z.
 - replace k with (1*k) at 2 by lia. apply mul_shifts,shift_var;exact M.
Qed.
Lemma read e f i p b : touch p (cell f i 16) ->
 Carried.keeps f p -> motion unitUp i p=Some true -> bound p b ->
 bound (While e p) (slots 16*(1+b)).
Proof.
 intros H A M B. exact (affine e p _ 16 b ltac:(unfold hi;lia) H (moves _ _ _ _ A M) B).
Qed.
