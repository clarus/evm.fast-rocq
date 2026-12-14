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
From Candidate Require Import Progress Stride Gas.
From Candidate Require Import Bytes Literals OnePair.
Definition pairLoop :=
 match routine guestFn_bls_g2_msm_exec with
 | DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _
   (Dec _ _ _ (Seq loop _))))) => loop
 | _ => Skip end.
Definition item := match pairLoop with While _ p => p | _ => Skip end.
Definition pairs := strlit "k".
Lemma actual_loop : pairLoop = While (less pairs) item.
Proof. reflexivity. Qed.
Local Opaque installed enhanced groupTable.
Lemma one_item {F} : @progress F pairs 1 item.
Proof.
 cbn [item pairLoop routine guestFn_bls_g2_msm_exec body].
 repeat first [apply prog_dec; [discriminate|discriminate|]
 | apply prog_deccall; [discriminate|discriminate|]
 | apply prog_seq | apply prog_if | apply still_call | apply still_store
 | apply still_return | apply still_skip | apply next_index;discriminate].
Qed.
Definition inspectCost := 1+0.
Definition addCost := N.max (1+289) (1+6915).
Definition bodyFee :=
 1+1054 + (N.max (inspectCost+0) 0 +
  (1+2463124+(N.max (inspectCost+0) 0+
  (1+(4+32)+(0+(2463117+(addCost+0))))))).
Lemma explicit_price : bodyFee = 4934252.
Proof. reflexivity. Qed.
Theorem item_cost {F} : @Cost F installed item bodyFee.
Proof.
 destruct (open_prices _ g2prices) as (_&Add&_&_&_&R).
 cbn [item pairLoop routine guestFn_bls_g2_msm_exec body]. unfold bodyFee,inspectCost,addCost.
 apply dec_bound.
 eapply dec_call_bound; [exact group_sound|exact decode_price|].
 apply compose.
 - apply Source.choose;[apply compose|apply zero_cost;exact I].
   + eapply call_bound; [exact enhanced_sound|exact R|exact I].
   + apply zero_cost; exact I.
 - eapply dec_call_bound; [exact group_sound|exact subgroup_value|].
   apply compose.
   + apply Source.choose; [apply compose|apply zero_cost;exact I].
     * eapply call_bound; [exact enhanced_sound|exact R|exact I].
     * apply zero_cost;exact I.
   + apply read32. apply compose;[apply zero_cost;exact I|].
     apply compose;[apply g2_four|]. apply compose;[|apply zero_cost;exact I].
     apply Source.choose.
     * eapply call_bound;[exact enhanced_sound|exact copy_value|exact I].
     * eapply call_bound;[exact enhanced_sound|exact Add|exact I].
Qed.
Theorem msm_loop_budget {F} (s : state 64 F) k :
 code s = installed -> pair pairs s 0 k -> k < 2^63 ->
 clock s <= k*4934253 + clock (snd (evaluate (pairLoop,s))).
Proof.
 intros C P B. rewrite actual_loop.
 exact (iterations _ _ _ _ _ _ (signed_less _) one_item item_cost s C P B).
Qed.
Print Assumptions msm_loop_budget.
