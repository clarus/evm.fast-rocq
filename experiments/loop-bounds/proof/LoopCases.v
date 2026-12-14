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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped.
From Candidate.VisitBounds Require Import Completion Unpack.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Definition follow e p z u r t :=
 match z with
 | None | Some panSem.Continue => run (While e p) u r t
 | Some panSem.Break => r=None /\ t=u
 | _=>r=z /\ t=u end.
Lemma enter e p s r t : Contract.test s e true->run (While e p) s r t->
 exists z u,run p (dec_clock s) z u /\ follow e p z u r t.
Proof.
 intros A [E H]. pose proof E as F. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold Contract.test in A. rewrite A in E. cbn beta iota in E.
 change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true in E.
 destruct (clock s=?0) eqn:K;[reject E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:G.
 exists z,u. split;[split;[exact G|eapply body_ok;[exact F|exact H|exists (n2w 1);auto|exact G]]|].
 destruct z as [[]|];try (injection E as U V;subst;split;reflexivity);split;assumption.
Qed.
Lemma leave e p s r t : Contract.test s e false -> run (While e p) s r t ->r=None /\ t=s.
Proof.
 intros A [E R];rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold Contract.test in A. rewrite A in E. injection E as U V;auto.
Qed.
Lemma skip s r t : run Skip s r t->r=None /\ t=s.
Proof. intros [E H];rewrite evaluate_unfold in E;injection E as U V;auto. Qed.
Lemma breaking s r t : run panLang.Break s r t->r=Some panSem.Break /\ t=s.
Proof. intros [E H];rewrite evaluate_unfold in E;injection E as U V;auto. Qed.
Lemma set x e s r t v : eval s e=Some v->run (Assign Local x e) s r t->
 r=None /\ t=set_var x v s.
Proof.
 intros A E. destruct (setting _ _ _ _ _ E) as (y&F&R&T).
 rewrite A in F;injection F as <-;auto.
Qed.
Lemma ret e s r t v : eval s e=Some v->run (panLang.Return e) s r t->
 r=Some (panSem.Return v) /\ t=empty_locals s.
Proof.
 intros A E. destruct (Unpack.leave _ _ _ _ E) as (y&F&R&T).
 rewrite A in F;injection F as <-;auto.
Qed.
Lemma seq p q s r t :
 (forall z u,run p s z u->z=None)->run (Seq p q) s r t->
 exists u,run p s None u /\ run q u r t.
Proof.
 intros A E;destruct (separate _ _ _ _ _ E) as [[W M]|K];[contradiction (W (A _ _ M))|exact K].
Qed.
Lemma scope x sh e p s r t v : eval s e=Some v -> run (Dec x sh e p) s r t ->
 exists u,run p (set_var x v s) r u /\ t=restore x s u.
Proof.
 intros V E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (y&u&F&_&M&T).
 rewrite V in F;injection F as <-;exists u;auto.
Qed.
Lemma sequence x e q s r t v : eval s e=Some v -> run (Seq (Assign Local x e) q) s r t->
 run q (set_var x v s) r t.
Proof.
 intros V E. destruct (separate _ _ _ _ _ E) as [[D F]|(u&F&G)].
 - exact (False_rect _ (D (proj1 (set _ _ _ _ _ _ V F)))).
 - destruct (set _ _ _ _ _ _ V F) as [_ ->];assumption.
Qed.
