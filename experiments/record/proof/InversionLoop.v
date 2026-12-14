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
From Candidate.Round Require Import Mapped Progress Meter FiniteWalk Scoped Walks AtZero Euclid Falls Halving.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Import panLang.
Implicit Types (A B:Datum).
Definition outcome A B p := forall s t,proper s -> evaluate (p,s)=(None,t) ->
 exists a b,A s=Some a /\ B s=Some b /\
 ((b<=a /\ A t=Some (a-b) /\ B t=Some b) \/ (a<=b /\ A t=Some a /\ B t=Some (b-a))).
Definition steady A B p := forall s t,evaluate (p,s)=(None,t) -> A t=A s /\ B t=B s.
Definition amount A B s := match A s,B s with Some a,Some b=>fuel a b|_,_=>1 end.
Definition advances A B p := forall s t,proper s->evaluate (p,s)=(None,t)->
 amount A B t < amount A B s.
Lemma forward A B p q : steady A B p -> advances A B q -> advances A B (Seq p q).
Proof.
 intros D C s t P E. destruct (AtZero.join _ _ _ _ E) as [u [F G]].
 destruct (D _ _ F) as [H K]. specialize (C _ _ (proper_end _ _ _ _ F P) G).
 unfold amount in *;rewrite H,K in C;exact C.
Qed.
Lemma after n A B e p g q z :
 chain n e p A B -> chain n g q B A -> outcome A B z ->
 advances A B (Seq (While e p) (Seq (While g q) z)).
Proof.
 intros I J D s t P E.
 destruct (AtZero.join _ _ _ _ E) as [u [F K]],(AtZero.join _ _ _ _ K) as [v [G H]].
 pose proof (proper_end _ _ _ _ F P) as U.
 destruct (D _ _ (proper_end _ _ _ _ G U) H) as (c&d&C&T&R).
 destruct (Halving.progress _ _ _ _ _ I _ _ P F) as [X L].
 destruct (Halving.progress _ _ _ _ _ J _ _ U G) as [Y M].
 rewrite Y in C. destruct (L _ C) as (a&S&A1),(M _ T) as (b&Z&B1). rewrite X in Z.
 unfold amount;rewrite S,Z.
 destruct R as [(Q&W&V)|(Q&W&V)];rewrite W,V;
 [exact (decrease _ _ _ _ A1 B1 Q)|exact (decrease_right _ _ _ _ A1 B1 Q)].
Qed.
Lemma full n A B e p g q r h h1 k guard :
 chain n e p A B -> chain n g q B A ->
 (forall s,A (dec_clock s)=A s /\ B (dec_clock s)=B s) ->
 steady A B h -> plain h -> steady A B h1 -> plain h1 -> outcome A B r -> plain r ->
 Meter.finite (Seq h (Seq h1 (Seq (While e p) (Seq (While g q) r)))) k ->
 Meter.finite (While guard (Seq h (Seq h1 (Seq (While e p) (Seq (While g q) r))))) (quota n*(1+k)).
Proof.
 intros I J D F M F1 M1 O L T. apply (Walks.repeated _ _ (amount A B));[|exact T].
 split.
 - intros s P. unfold amount. destruct (A s) eqn:U,(B s) eqn:V;try (unfold quota;lia).
   apply Euclid.small;[eapply (cap _ _ _ _ _ I);exact U|eapply (cap _ _ _ _ _ J);exact V].
 - intros s P G. split;[unfold amount,fuel;destruct (A s),(B s);lia|].
   intros z t E R.
   pose proof (Falls.seq _ _ M (Falls.seq _ _ M1 (Falls.seq _ _ (Falls.loop e p) (Falls.seq _ _ (Falls.loop g q) L)))) as X.
   assert (U:z=None) by (apply (X _ _ _ E);destruct z as [[]|];try contradiction;exact Logic.I).
   subst z.
   pose proof (forward _ _ _ _ F (forward _ _ _ _ F1 (after _ _ _ _ _ _ _ _ I J O)) (dec_clock s) t P E) as H.
   unfold amount in H;rewrite (proj1 (D s)),(proj2 (D s)) in H;exact H.
Qed.
Lemma simple A B p : (forall s t,evaluate (p,s)=(None,t)->t=s) -> steady A B p.
Proof. intros H s t E;rewrite (H _ _ E);auto. Qed.
Definition empty p := forall s t,evaluate (p,s)=(None,t)->t=s.
Lemma skip : empty Skip.
Proof. intros s t E;rewrite evaluate_unfold in E;injection E as U;subst;reflexivity. Qed.
Lemma stop e : empty (panLang.Return e).
Proof. intros s t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;destruct (eval s e);[destruct (_<=?32)|];discriminate E. Qed.
Lemma branch e p q : empty p ->empty q->empty (If e p q).
Proof.
 intros A B s t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try discriminate E.
 destruct (negb _);[apply A|apply B];exact E.
Qed.
Ltac trivial_prefix := first [apply skip|apply stop|apply branch;trivial_prefix].
