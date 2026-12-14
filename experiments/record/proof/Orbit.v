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
From Candidate.Round Require Import Mapped Meter FiniteWalk Projected Echo.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Section Orbit.
Context (e:exp 64) (p:prog 64).
Context (valid:VM->Prop) (gone:VM->Prop) (ready:VM->Prop) (fixed:VM->VM->Prop) (key:VM->N) (size:N).
Hypothesis self: forall s,fixed s s.
Hypothesis join: forall s t u,fixed s t->fixed t u->fixed s u.
Hypothesis sink: forall s, gone s->not (enabled e s).
Hypothesis advance:forall s t,proper s->valid s->turn e p s t->
  gone t \/ (valid t /\ ready t /\ fixed s t).
Hypothesis lock:forall s t,fixed s t->ready s->ready t->key s=key t -> Echo.erase s=Echo.erase t.
Hypothesis cap:forall s,key s<size.
Hypothesis skip:forall s t,Echo.erase s=Echo.erase t->key s=key t.
Hypothesis end_key:forall s t,ready s->gone t->key s<>key t.
Inductive path : VM->VM->Prop :=
| here s : path s s
| next s t u : turn e p s t->path t u->path s u.
Lemma then_step s t u : path s t -> turn e p t u ->path s u.
Proof. intros M T;induction M;[eapply next;[exact T|constructor]|eapply next;eauto]. Qed.
Lemma linear a s t : path a s -> path a t ->path s t \/ path t s.
Proof.
 intros M;revert t. induction M as [|a b s U V IH];intros t K;[auto|].
 inversion K;subst;[right;eapply next;eassumption|].
 match goal with G:turn e p a ?z|-_=>pose proof (FiniteWalk.unique _ _ _ _ _ U G) as D;try subst z end.
 apply IH;assumption.
Qed.
Lemma travels s t : path s t -> proper s ->valid s -> ~gone t ->fixed s t.
Proof.
 intros H. induction H as [|s u t T M I];[intros;apply self|].
 intros P V G.
 destruct (advance s u P V T) as [S|[X [Y Z]]].
 - inversion M;subst;[contradiction|]. exfalso;apply (sink _ S).
   match goal with F:turn e p _ _ |- _ => exact (proj1 F) end.
 - destruct T as [_ (r&E&_)]. exact (join _ _ _ Z (I (proper_end _ _ _ _ E P) X G)).
Qed.
Definition invariant a s:=path a s /\proper s /\ (gone s \/ valid s).
Definition mark s i:=i=key s /\ (ready s \/ gone s).
Lemma move a s t : invariant a s->turn e p s t->invariant a t /\ exists i,mark t i.
Proof.
 intros [M [P [G|V]]] T;[exfalso;exact (sink s G (proj1 T))|].
 assert (Q:proper t) by (destruct T as [_ (r&E&_)];exact (proper_end _ _ _ _ E P)).
 pose proof (then_step _ _ _ M T) as J.
 destruct (advance s t P V T) as [Z|[Z [R H]]];split;try (unfold invariant;auto);
 exists (key t);unfold mark;auto.
Qed.
Lemma count a n : proper a->valid a->moves e p a n->N.of_nat n<=1+size.
Proof.
 intros P V M. apply (Projected.steps e p (invariant a) mark size (move a)) with (s:=a).
 - intros s x [-> _];apply cap.
 - intros s t u x [S [U [G|J]]] [T [W [K|L]]] [X [A|A]] [Y [B|B]] F D;
   try solve [exfalso;exact (sink s G (proj1 F))|exfalso;exact (sink s A (proj1 F))|
    exfalso;apply (end_key _ _ A B);congruence|exfalso;apply (end_key _ _ A K);congruence].
   assert (E:Echo.erase s=Echo.erase t).
   { destruct (linear _ _ _ S T) as [H|H].
     - apply lock;try assumption;[apply (travels _ _ H U J);intro Z;exact (end_key _ _ B Z eq_refl)|congruence].
     - symmetry;apply lock;try assumption;[apply (travels _ _ H W L);intro Z;exact (end_key _ _ A Z eq_refl)|congruence]. }
   destruct (Echo.together _ _ _ _ _ E F D) as [v [O Q]].
   destruct (move _ _ _ (conj S (conj U (or_intror J))) F) as [_ [i [-> R]]].
   destruct (move _ _ _ (conj T (conj W (or_intror L))) O) as [_ [j [-> Z]]].
   exists v,(key u);split;[exact O|]. split;split;auto.
 - unfold invariant;split;[constructor|auto].
 - exact M.
Qed.
End Orbit.
