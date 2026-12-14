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
From Candidate Require Import Witness Scalar Counter.
Definition put (t : Table) (f : funname) (b : N) : Table :=
 fun g => if decide (f = g) then Some b else t g.
Lemma put_sound {F} t f b d :
 @Sound F installed t ->
 FLOOKUP installed f = binding d ->
 @Cost F installed (routine d) b ->
 @Sound F installed (put t f b).
Proof.
 intros A G B g n. unfold put. destruct (decide (f=g)) as [E|]; [subst g|exact (A g n)].
 intros H args p lc ret L. injection H as H; subst n.
 unfold lookup_code in L. rewrite G in L.
 destruct d; cbn [binding] in L; try discriminate L.
 destruct (_ && _)%bool in L; [|discriminate L].
 injection L as Q U V; subst p. exact B.
Qed.
Lemma many_sound {F} t fs :
 @Sound F installed t -> @Sound F installed (fold_left (extend installed) fs t).
Proof.
 revert t. induction fs; [auto|]. intros. apply IHfs,extend_sound; assumption.
Qed.
Definition baseCosts := put (put (put (fun _ => None)
  (strlit "fp2_copy") 97) (strlit "fp2_set_zero") 97) (strlit "g2_copy") 289.
Definition enhanced := fold_left (extend installed) planNames baseCosts.
Theorem enhanced_sound {F} : @Sound F installed enhanced.
Proof.
 apply many_sound.
 refine (put_sound _ _ _ guestFn_g2_copy _ _ g2_copy_cost).
 - refine (put_sound _ _ _ guestFn_fp2_set_zero _ _ fp2_zero_cost).
   + refine (put_sound _ _ _ guestFn_fp2_copy _ _ fp2_copy_cost).
     * intros g n H. discriminate H.
     * exact (eq_refl (binding guestFn_fp2_copy) <: FLOOKUP installed (strlit "fp2_copy") = binding guestFn_fp2_copy).
   + exact (eq_refl (binding guestFn_fp2_set_zero) <: FLOOKUP installed (strlit "fp2_set_zero") = binding guestFn_fp2_set_zero).
 - exact (eq_refl (binding guestFn_g2_copy) <: FLOOKUP installed (strlit "g2_copy") = binding guestFn_g2_copy).
Qed.
Definition g2Costs (t : Table) :=
 (t (strlit "g2_double"),t (strlit "g2_add"),t (strlit "g2_set_inf"),
  t (strlit "heap_mark"),t (strlit "alloc"),t (strlit "heap_release")).
Definition g2Vector := (Some 2702,Some 6915,Some 100,Some 0,Some 2,Some 0).
Lemma g2prices : g2Costs enhanced = g2Vector.
Proof. exact (eq_refl g2Vector <: g2Costs enhanced = g2Vector). Qed.
Local Opaque installed enhanced.
Lemma open_prices t : g2Costs t = g2Vector ->
 t (strlit "g2_double") = Some 2702 /\ t (strlit "g2_add") = Some 6915 /\
 t (strlit "g2_set_inf") = Some 100 /\ t (strlit "heap_mark") = Some 0 /\
 t (strlit "alloc") = Some 2 /\ t (strlit "heap_release") = Some 0.
Proof. unfold g2Costs,g2Vector. intro E. injection E; auto 8. Qed.

Theorem g2_loop_numeric {F} (s : state 64 F) :
 code s = installed -> number indexName s <= 256 ->
 clock s <= 2462720 + clock (snd (evaluate (scalarLoop,s))).
Proof.
 destruct (open_prices _ g2prices) as (D&A&_).
 exact (scalar_256 _ _ _ _ s enhanced_sound D A).
Qed.
Print Assumptions g2_loop_numeric.
