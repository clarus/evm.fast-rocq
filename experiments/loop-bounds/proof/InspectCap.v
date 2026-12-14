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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Stream Ledger Catalogue Counts Weights Four Classes Groups TinyWeights Bands Attach Wrapped MeasuredPhase.
From Candidate Require Import GasBilling FeeTable Reduced RollOption.
From Stdlib Require Import List.
Import ListNotations.
From Candidate.VisitBounds Require Import VisitCap.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).

Definition quiet D := repeats D=none.
Definition estimate D p b := forall s,proper s->inspect D p s<=b.
Fixpoint top m p : option N :=
 match p with
 | Seq l r=>joinCost N.add (top m l) (top m r)
 | If _ l r=>joinCost N.max (top m l) (top m r)
 | Dec _ _ _ a=>top m a
 | DecCall _ _ f _ a=>joinCost N.add (m f) (top m a)
 | Call _ f _=>m f
 | _=>Some 0 end.

Lemma see D m : quiet D -> watch D m ->
 forall p b,top m p=Some b->estimate D p b.
Proof.
 intros Z M. induction p as [|x sh e q IH| | | | | |p J q K|e p J q K|e q K| | |
 k f xs|x sh f xs q IH| | | | | | |];intros b Y s P;
 cbn [inspect];try apply N.le_0_l;cbn [top] in Y.
 - destruct (eval s e) as [v|];[|apply N.le_0_l]. destruct (bool_decide _);[apply (IH _ Y (set_var x v s) P)|apply N.le_0_l].
 - destruct (top m p) as [a|],(top m q) as [c|];try discriminate Y.
   injection Y as Y. subst b. apply N.add_le_mono;[apply (J a eq_refl s P)|].
   destruct (evaluate (p,s)) as [[r|] t] eqn:E;[apply N.le_0_l|apply (K c eq_refl t (proper_end _ _ _ _ E P))].
 - destruct (top m p) as [a|],(top m q) as [c|];try discriminate Y.
   injection Y as Y. subst b. destruct (eval s e) as [[[w]| | ]|];try apply N.le_0_l.
   destruct (negb _);[eapply N.le_trans;[apply (J a eq_refl s P)|apply N.le_max_l]|
      eapply N.le_trans;[apply (K c eq_refl s P)|apply N.le_max_r]].
 - unfold quiet in Z;rewrite Z;apply N.le_0_l.
 - unfold probe. destruct (OPT_MMAP _ _) as [args|];[|apply N.le_0_l].
   rewrite (proj1 P). destruct (lookup_code _ _ _) as [[a [loc ret]]|] eqn:L;[|apply N.le_0_l].
   destruct (clock s=?0);[apply N.le_0_l|exact (M f b Y args a loc ret L (Meter.entry s loc) P)].
 - destruct (m f) as [a|] eqn:A,(top m q) as [c|];try discriminate Y.
   injection Y as Y. subst b. destruct (OPT_MMAP _ _) as [args|];[|apply N.le_0_l].
   rewrite (proj1 P). destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:L;[|apply N.le_0_l].
   destruct (clock s=?0);[apply N.le_0_l|].
   apply N.add_le_mono;[exact (M f a A args p loc ret L (Meter.entry s loc) P)|].
   destruct (evaluate (p,_)) as [[[| | | |v| | ]|] u] eqn:E;try apply N.le_0_l.
   destruct (_ && _)%bool;[exact (IH c eq_refl (Meter.later s x v u) (proper_end _ _ _ _ E P))|apply N.le_0_l].
Qed.
Definition one f b : Table := fun g=>if decide (f=g) then Some b else Some 0.
Lemma lift D f fn b : FLOOKUP installed f=binding fn -> estimate D (routine fn) b ->
 watch (above D f) (one f b).
Proof.
 intros B H g a Y args p loc ret L s C. unfold one in Y. cbn [calls above].
 destruct (decide _) as [X|X];[|apply N.le_0_l]. injection Y as Y. subst g a.
 unfold lookup_code in L. rewrite B in L.
 destruct fn;try discriminate L. unfold binding in L.
 destruct (_ && _)%bool in L;[|discriminate L]. injection L as F U K. subst p. exact (H s C).
Qed.
