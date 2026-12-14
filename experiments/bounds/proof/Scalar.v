(** The actual G2 scalar loop. Only the two callee bounds are parameters.
    No assumptions on the values of the tested scalar bits. *)
From Galette Require Import Base.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem.
From InitE.Guest Require Import Ast.
From Candidate Require Import Source Guest Loops Frame Counter.
Open Scope hol_string_scope.
Open Scope N_scope.
Definition scalarLoop : prog 64 :=
 match guestFn_g2_mul with
 | Function f =>
   match body f with
   | DecCall _ _ _ _ (DecCall _ _ _ _
     (Seq _ (Dec _ _ _ (Dec _ _ _ (Seq loop _))))) => loop
   | _ => Skip end
 | _ => Skip end.
Definition indexName := strlit "i".
Definition tailBody :=
 match scalarLoop with While _ (Seq _ p) => p | _ => Skip end.
Lemma exact_scalar_loop :
 scalarLoop = While (testing indexName) (Seq (subtract indexName) tailBody).
Proof. reflexivity. Qed.
Lemma tail_preserves : preserves indexName tailBody = true.
Proof. vm_compute; reflexivity. Qed.
Lemma tail_charge t d a :
 t (strlit "g2_double") = Some d -> t (strlit "g2_add") = Some a ->
 charge t (Seq (subtract indexName) tailBody) = Some ((1+d)+(1+a)).
Proof.
 intros D A.
 change (joinCost N.add (Some 0)
  (joinCost N.add (joinCost N.max (enter (t (strlit "g2_double"))) (Some 0))
   (joinCost N.max (joinCost N.add (enter (t (strlit "g2_add"))) (Some 0)) (Some 0))) =
      Some ((1+d)+(1+a))).
 rewrite D,A. unfold enter,joinCost. rewrite !N.max_0_r,!N.add_0_r. reflexivity.
Qed.

Theorem scalar_clock {F} env t d a (s : state 64 F) :
 @Sound F env t ->
 t (strlit "g2_double") = Some d -> t (strlit "g2_add") = Some a ->
 code s = env ->
 clock s <= number indexName s * (3+d+a) + clock (snd (evaluate (scalarLoop,s))).
Proof.
 intros S D A H.
 pose proof (charge_sound env t S _ _ (tail_charge t d a D A)) as P.
 rewrite exact_scalar_loop. replace (3+d+a) with (1+(1+d+(1+a))) by lia.
 exact (countdown indexName tailBody env _ tail_preserves P s H).
Qed.
Theorem scalar_256 {F} env t d a (s : state 64 F) :
 @Sound F env t ->
 t (strlit "g2_double") = Some d -> t (strlit "g2_add") = Some a ->
 code s = env -> number indexName s <= 256 ->
 clock s <= 256*(3+d+a) + clock (snd (evaluate (scalarLoop,s))).
Proof.
 intros S D A H B. eapply N.le_trans; [exact (scalar_clock _ _ _ _ s S D A H)|].
 apply N.add_le_mono_r,N.mul_le_mono_r,B.
Qed.
Print Assumptions scalar_clock.
