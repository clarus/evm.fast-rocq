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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
(** Only locals affect the result. Comparing two completed runs
    avoids imposing any assumptions on their initial clocks. *)
Definition usual r := match r with None|Some (panSem.Return _)=>True|_=>False end.
Definition agree s r t z h :=
 r=z /\ locals t=locals h /\ memory t=memory s /\ usual r.
Definition pure p := forall s u r t z h,
 proper s->proper u->locals s=locals u->run p s r t->run p u z h->agree s r t z h.
Lemma set_eq x v s u : locals s=locals u -> locals (set_var x v s)=locals (set_var x v u).
Proof. cbn [locals set_var set_locals];intros ->;reflexivity. Qed.
Lemma restore_eq x s u t h r z :
 locals s=locals u -> agree s r t z h -> agree s r (restore x s t) z (restore x u h).
Proof.
 intros L (A&B&C&D). unfold agree,restore. cbn [locals memory set_locals].
 rewrite A,B,C,L. repeat split;congruence.
Qed.
Lemma skip : pure Skip.
Proof.
 intros s u r t z h P Q L [E _] [F _]. rewrite evaluate_unfold in E,F.
 injection E as A B;injection F as C D;subst;repeat split;assumption.
Qed.
Lemma stop e : expression e=true -> pure (panLang.Return e).
Proof.
 intros K s u r t z h P Q L E F.
 destruct (leave _ _ _ _ E) as (v&A&->&->).
 destruct (leave _ _ _ _ F) as (y&B&->&->).
 rewrite (expr _ K _ _ L) in A. rewrite B in A;injection A as ->. repeat split.
Qed.
Lemma assign x e : expression e=true -> pure (Assign Local x e).
Proof.
 intros K s u r t z h P Q L E F.
 destruct (setting _ _ _ _ _ E) as (v&A&->&->).
 destruct (setting _ _ _ _ _ F) as (y&B&->&->).
 rewrite (expr _ K _ _ L) in A. rewrite B in A;injection A as ->. repeat split;apply set_eq,L.
Qed.
Lemma primitive x op xs : LocalExpr.arguments xs=true->pure (Primitive x op xs).
Proof.
 intros K s u r t z h P Q L [E A] [F B].
 rewrite evaluate_unfold in E,F;cbn [evaluate_body] in E,F.
 rewrite (LocalExpr.args _ K _ _ L) in E.
 destruct (OPT_MMAP _ _) as [vs|];[|reject E].
 destruct (pan_primop _ _) as [v|];[|reject E].
 destruct (is_valid_value s _ _ _);[|reject E].
 destruct (is_valid_value u _ _ _);[|reject F].
 injection E as R T;injection F as Z H;subst.
 repeat split;apply set_eq,L.
Qed.
Lemma dec x sh e p : expression e=true -> pure p -> pure (Dec x sh e p).
Proof.
 intros K M s u r t z h P Q L E F.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (a&b&A&_&V&->).
 destruct (Unpack.scope _ _ _ _ _ _ _ F) as (c&d&B&_&W&->).
 rewrite (expr _ K _ _ L) in A. rewrite B in A;injection A as ->.
 apply restore_eq;[exact L|].
 exact (M (set_var x a s) (set_var x a u) _ _ _ _ P Q (set_eq x a _ _ L) V W).
Qed.
Lemma branch e p q : expression e=true -> pure p->pure q->pure (If e p q).
Proof.
 intros K M N1 s u r t z h P Q L [E A] [F B].
 rewrite evaluate_unfold in E,F;cbn [evaluate_body] in E,F.
 rewrite (expr _ K _ _ L) in E. destruct (eval u e) as [[[w]| | ]|];try solve [reject E].
 destruct (negb _);[apply M with u|apply N1 with u];try assumption;split;assumption.
Qed.
Lemma seq p q : pure p->pure q->pure (Seq p q).
Proof.
 intros M N1 s u r t z h P Q L E F.
 destruct (separate _ _ _ _ _ E) as [[W A]|(v&A&B)];
 destruct (separate _ _ _ _ _ F) as [[X D]|(y&D&J)].
 - exact (M _ _ _ _ _ _ P Q L A D).
 - exfalso;apply W;exact (proj1 (M _ _ _ _ _ _ P Q L A D)).
 - exfalso;apply X;symmetry;exact (proj1 (M _ _ _ _ _ _ P Q L A D)).
 - destruct (M _ _ _ _ _ _ P Q L A D) as [_ [T [K _]]].
   destruct (N1 _ _ _ _ _ _ (outcome_ok _ _ _ _ P A) (outcome_ok _ _ _ _ Q D) T B J)
    as [U [V [Y Z]]]. unfold agree;rewrite <-K;auto.
Qed.

Lemma loop e p : expression e=true -> pure p -> pure (While e p).
Proof.
 intros K M s. remember (clock s) as k eqn:J;revert s J.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J u r t z h P Q L [E A] [F B].
 pose proof E as VE. pose proof F as VF.
 rewrite evaluate_unfold in E,F;cbn [evaluate_body] in E,F.
 pose proof (expr _ K _ _ L) as R. rewrite R in E.
 destruct (eval u e) as [[[w]| | ]|] eqn:W;try solve [reject E].
 destruct (negb _) eqn:T;[|injection E as U V;injection F as Y Z;subst;repeat split;assumption].
 destruct (clock s=?0) eqn:S0;[reject E|]. destruct (clock u=?0) eqn:U0;[reject F|].
 assert (S1:enabled e s) by (exists w;auto). assert (U1:enabled e u) by (exists w;auto).
 rewrite fix_clock_evaluate in E,F.
 destruct (evaluate (p,dec_clock s)) as [a v] eqn:D, (evaluate (p,dec_clock u)) as [b y] eqn:G.
 destruct (M (dec_clock s) (dec_clock u) a v b y P Q L
    (conj D (body_ok _ _ _ _ _ _ _ VE A S1 D))
    (conj G (body_ok _ _ _ _ _ _ _ VF B U1 G))) as [Z [O [H I]]].
 subst b. destruct a as [[]|];try contradiction.
 - injection E as U V;injection F as Y Z;subst;repeat split;assumption.
 - pose proof (evaluate_clock _ _ _ _ D). cbn [clock dec_clock set_clock] in H0.
   apply N.eqb_neq in S0.
   destruct (IH (clock v) ltac:(lia) v eq_refl y r t z h
    (proper_end _ _ _ _ D P) (proper_end _ _ _ _ G Q) O (conj E A) (conj F B))
    as [U [V [Y Z]]]. change (memory v=memory s) in H. unfold agree;rewrite <-H;auto.
Qed.
