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
From Candidate.Round Require Import Mapped Charge Meter FiniteWalk Scoped.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)).
Definition good r := r<>Some panSem.Error /\ r<>Some panSem.TimeOut.
Definition run p s r t := evaluate (p,s)=(r,t) /\ good r.
Definition Post := option (result 64) -> VM -> Prop.
Implicit Types (P Q:Post).
Definition next (C:VM->Prop) : Post := fun r s=>r=None /\ C s.
Definition returns (C:v 64->VM->Prop) : Post := fun r s=>exists v,r=Some (panSem.Return v) /\ C v s.
Definition after (C:VM->Prop) P : Post := fun r t=>match r with None=>C t|_=>P r t end.
Definition trip s p b P := forall r t,run p s r t -> clock s<=b+clock t /\ P r t.
Definition price p b := forall s r t,proper s->run p s r t->clock s<=b+clock t.
Definition gives p (B:VM->Post) := forall s r t,proper s->run p s r t->B s r t.
Definition paid f b := forall (args:list (v 64)) p loc ret,
 lookup_code installed f args=Some (p,(loc,ret))-> price p b.
Definition book (m:Table) := forall f b,m f=Some b->paid f b.
Lemma normal : good None.
Proof. split;discriminate. Qed.
Lemma lift p b : Meter.finite p b -> price p b.
Proof.
 intros M s r t C [E [_ R]]. specialize (M _ _ _ C E R). unfold none in M;lia.
Qed.
Lemma known f b : child blank f b -> paid f b.
Proof. intros H a p l r L. apply (lift _ _ (H a p l r L)). Qed.
Lemma apply_price s p b P : price p b -> proper s ->
 (forall r t,run p s r t->P r t) -> trip s p b P.
Proof. intros A C H r t E;split;[exact (A _ _ _ C E)|exact (H _ _ E)]. Qed.
Lemma weaken s p a b P Q : trip s p a P->a<=b->(forall r t,P r t->Q r t)->trip s p b Q.
Proof. intros A B H r t E;destruct (A _ _ E);split;[lia|auto]. Qed.
Lemma outcome_ok p s r t : proper s->run p s r t->proper t.
Proof. intros P [E _];exact (proper_end _ _ _ _ E P). Qed.
Lemma seq s p q a b (C:VM->Prop) P :
 trip s p a (after C P) ->
 (forall t,proper t->C t->trip t q b P) -> proper s ->
 trip s (Seq p q) (a+b) P.
Proof.
 intros A B V r t [E R]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[z|] u] eqn:G.
 - injection E as F H;subst r t. destruct (A _ _ (conj G R)) as [D X];split;[lia|exact X].
 - destruct (A _ _ (conj G normal)) as [D X].
   destruct (B _ (proper_end _ _ _ _ G V) X _ _ (conj E R));split;[lia|assumption].
Qed.
Ltac reject E := injection E as U1 U2;subst;unfold good in *;intuition congruence.
Lemma body_ok e p s r t z u :
 evaluate (While e p,s)=(r,t) -> good r ->
 enabled e s -> evaluate (p,dec_clock s)=(z,u) -> good z.
Proof.
 intros E H (w&W&T&Z) F. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite W,T,Z,fix_clock_evaluate,F in E.
 split;intro Y;subst z;injection E as U V;subst;destruct H;contradiction.
Qed.
