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
From Candidate Require Import FlowCheck ReadLength.
From Candidate Require Import SplitList.
From Candidate Require Import Propagate.
From Candidate Require Import CountReturn.
From Candidate Require Import LengthBound.
From Candidate Require Import DecodeList.
Local Opaque installed.
Section Fail.
Context {F:Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Definition free p :=
 forall s r u, code s=installed -> evaluate (p,s)=(r,u) -> stays r -> clock s<=clock u.
Lemma primitive p : @Cost F installed p 0 -> free p.
Proof. intros P s r u C T H. specialize (P s C);rewrite T in P;exact P. Qed.
Lemma let_free x sh e p : free p -> free (Dec x sh e p).
Proof.
 intros A s r u C T K. rewrite evaluate_unfold in T;cbn [evaluate_body] in T.
 destruct (eval s e) as [v|];[|injection T as J U;subst;contradiction].
 destruct (bool_decide _);[|injection T as J U;subst;contradiction].
 destruct (evaluate (p,_)) as [a t] eqn:E. injection T as J U;subst r u.
 exact (A (set_var x v s) _ _ C E K).
Qed.
Lemma choose_free e p q : free p -> free q -> free (If e p q).
Proof.
 intros A B s r u C T K. rewrite evaluate_unfold in T;cbn [evaluate_body] in T.
 destruct (eval s e) as [[[z]| | ]|];try (injection T as J U;subst;contradiction).
 destruct (negb _);[exact (A _ _ _ C T K)|exact (B _ _ _ C T K)].
Qed.
Lemma seq_free p q : free p -> free q -> free (Seq p q).
Proof.
 intros A B s r u C T K. rewrite evaluate_unfold in T;cbn [evaluate_body] in T.
 rewrite fix_clock_evaluate in T. destruct (evaluate (p,s)) as [[v|] t] eqn:E.
 - injection T as J U;subst r u;exact (A _ _ _ C E K).
 - exact (N.le_trans _ _ _ (A _ _ _ C E I) (B _ _ _ (same_code _ _ _ _ _ E C) T K)).
Qed.
Lemma aborts : @no_value F (routine guestFn_ssz_fail).
Proof.
 intros s v u H. rewrite evaluate_unfold in H. cbn [routine guestFn_ssz_fail body evaluate_body] in H.
 rewrite fix_clock_evaluate in H. rewrite evaluate_unfold in H. cbn [evaluate_body] in H.
 destruct (FLOOKUP _ _);[destruct (eval s _);[destruct (_ && _)%bool|]|];discriminate H.
Qed.
Lemma fail_free xs : free (Call (Some (None,None)) (strlit "ssz_fail") xs).
Proof.
 intros s r u C T K. rewrite evaluate_unfold in T;cbn [evaluate_body] in T.
 destruct (OPT_MMAP _ _) as [args|];[|injection T as J U;subst;contradiction].
 rewrite C in T. destruct (lookup_code installed _ _) as [[p [lc ret]]|] eqn:L;
 [|injection T as J U;subst;contradiction].
 assert (P:p=routine guestFn_ssz_fail) by
   (unfold lookup_code in L;rewrite fail_installed in L;cbn [binding guestFn_ssz_fail] in L;
   destruct (_ && _)%bool in L;[injection L as G Y V;subst;reflexivity|discriminate]).
 subst p. destruct (clock s=?0);[injection T as J U;subst;contradiction|].
 rewrite fix_clock_evaluate in T.
 destruct (evaluate (routine _,_)) as [[[| | | |z| | ]|] t] eqn:E;
   try (injection T as J U;subst;contradiction).
 exfalso;exact (aborts _ _ _ E).
Qed.
Lemma terminal e p (Inv:state 64 F->Prop) (R:state 64 F->N) : @Cost F installed p 1 -> free p ->
 (forall s, Inv s -> code s = installed) ->
 (forall s, Inv s -> enabled e s -> 0 < R s) ->
 (forall s r u, Inv s -> enabled e s -> evaluate (p,dec_clock s)=(r,u) -> stays r ->
  Inv u /\ R u<R s) ->
 pays e p Inv (fun s=>R s+1).
Proof.
 intros B A H L D s V G r u E. specialize (H s V).
 specialize (B (dec_clock s) H). rewrite E in B. cbn [snd clock dec_clock set_clock] in B.
 specialize (L s V G). split;[lia|]. intro K. destruct (D s r u V G E K).
 specialize (A (dec_clock s) _ _ H E K). cbn [clock dec_clock set_clock] in A. split;[assumption|lia].
Qed.
End Fail.
Ltac free_path :=
 repeat first [apply seq_free | apply let_free | apply choose_free | apply fail_free
 | apply primitive;apply zero_cost;exact I].
