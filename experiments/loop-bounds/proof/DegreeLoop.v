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
From Candidate.VisitBounds Require Import Completion Segment.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Section Descent.
Context (e:exp 64) (p:prog 64).
Context (size gate b:N) (rel:N -> Graph) (J:N -> N -> VM -> Prop).
Definition advances d x t := exists k y, J k y t /\
 ((k<d /\ rel d x None) \/ (k=d /\ rel d x (Some y))).
Definition exit_state t := exists d x,J d x t /\ d<gate.
Hypothesis fixed:forall d,single (rel d).
Hypothesis off:forall d x s,proper s->J d x s->
 eval s e=Some (ValWord (n2w 0))->d<gate.
Hypothesis on:forall d x s,proper s->J d x s->enabled e s->
 gate<=d /\ x<size /\ trip (dec_clock s) p b (next (advances d x)).
Theorem trace s d x r t :
 proper s -> J d x s -> run (While e p) s r t ->
 r=None /\ exit_state t /\ exists n,bill size gate rel d x n /\ clock s<=n*(1+b)+clock t.
Proof.
 remember (clock s) as k eqn:A. revert s d x A.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s d x A C H [E R].
 assert (D:evaluate (While e p,s)=(r,t)) by exact E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:F;try solve [reject E].
 destruct (negb _) eqn:T.
 - destruct (clock s=?0) eqn:Z;[reject E|].
   assert (Y:enabled e s) by (exists w;auto).
   destruct (on _ _ _ C H Y) as [G [S B]].
   rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [z u] eqn:M.
   destruct (B _ _ (conj M (body_ok _ _ _ _ _ _ _ D R Y M))) as [L [U (m&y&V&Q)]];subst z.
   pose proof (evaluate_clock _ _ _ _ M) as W. cbn [clock dec_clock set_clock] in L,W.
   apply N.eqb_neq in Z.
   destruct (IH (clock u) ltac:(lia) u _ _ eq_refl (proper_end _ _ _ _ M C) V (conj E R))
     as [U [P (n&N1&N2)]].
   split;[exact U|]. split;[exact P|]. exists (1+n).
   split;[exact (step _ _ _ fixed d x m y n G S N1 Q)|rewrite N.mul_add_distr_r;lia].
 - injection E as U V;subst r t. apply Bool.negb_false_iff in T;apply bool_decide_spec in T;subst w.
   pose proof (off _ _ _ C H F) as A0. split;[reflexivity|]. split.
   + exists d,x;auto.
   + exists 0;split;[apply start;exact A0|lia].
Qed.
Theorem cost s d x levels : proper s->J d x s->1+d-gate<=levels->
 trip s (While e p) (levels*size*(1+b)) (next exit_state).
Proof.
 intros C H L r t E. destruct (trace s d x r t C H E) as [U [P (n&N1&N2)]].
 split;[|split;assumption]. eapply N.le_trans;[exact N2|].
 apply N.add_le_mono_r,N.mul_le_mono_r.
 eapply N.le_trans;[exact (limit _ _ _ fixed _ _ _ N1)|].
 apply N.mul_le_mono_r,L.
Qed.
End Descent.
