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
From Candidate.Round Require Import Mapped WordData Contract Meter FiniteWalk Scoped Euclid Falls.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Import panLang.
Definition Datum := VM->option N.
Implicit Types (A B:Datum).
Record chain (n:N) (e:exp 64) p A B := {
 safe : plain p;
 cap : forall s a,A s=Some a -> a<2^n;
 pass : forall s a,A s=Some a -> eval s e=Some (ValWord (n2w 0)) -> a mod 2=1;
 reduce : forall s t,proper s -> evaluate (p,dec_clock s)=(None,t) ->
   exists a,A s=Some a /\ A t=Some (a/2) /\ B t=B s /\ (a=0->~done e p t)
}.
Definition height A s := match A s with Some a=>1+bits a|_=>1 end.
Lemma budget n e p A B b : chain n e p A B -> Meter.finite p b ->
 Meter.finite (While e p) ((1+n)*(1+b)).
Proof.
 intros [M C P D] F. apply (Scoped.no_test (fun _=>True));[auto|].
 apply (Scoped.loop _ (fun _=>True) _ _ (height A));[| |exact F].
 - intros s _ _;split;[exact I|]. unfold height. destruct (A s) eqn:L;[|lia].
   apply N.add_le_mono_l,bits_size,C with (s:=s);exact L.
 - intros s H _ G K. split;[unfold height;destruct (A s);lia|].
   intros t [_ (r&E&R)] T. assert (U:r=None) by (apply (M _ _ _ E);destruct r as [[]|];try contradiction;exact I).
   subst r. destruct (D _ _ H E) as (a&S&Y&Z&V).
   assert (0<a) by (destruct (N.eq_dec a 0) as [->|];[exfalso;apply V;auto|lia]).
   split;[exact I|]. unfold height. rewrite S,Y;apply N.add_lt_mono_l,bits_fall;assumption.
Qed.
Definition conclusion A B s t :=
 B t=B s /\ (forall b,A t=Some b-> exists a,A s=Some a /\ reduced a b).
Lemma progress n e p A B : chain n e p A B -> forall s t,
 proper s -> evaluate (While e p,s)=(None,t) -> conclusion A B s t.
Proof.
 intros [M C P D] s t H E. remember (clock s) as k eqn:J;revert s J H E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J H E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:L;try discriminate E.
 destruct (negb _) eqn:T.
 2:{ injection E as U;subst t;split;[reflexivity|]. intros b G;exists b;split;[exact G|].
    apply Bool.negb_false_iff,bool_decide_spec in T;subst w;apply Euclid.stop;exact (P _ _ G L). }
 destruct (clock s=?0) eqn:Z;[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [r u] eqn:F.
 assert (R:Motion.returns r) by (destruct r as [[]|];try discriminate E;exact I).
 pose proof (M _ _ _ F R) as U. subst r.
 pose proof (evaluate_clock _ _ _ _ F) as Y. cbn [clock dec_clock set_clock] in Y. apply N.eqb_neq in Z.
 destruct (D _ _ H F) as (a&S&V&W&_).
 destruct (IH (clock u) ltac:(lia) u eq_refl (proper_end _ _ _ _ F H) E) as [B1 W1].
 split;[congruence|]. intros b G.
 destruct (W1 _ G) as [c [A1 Q]]. rewrite V in A1;injection A1 as T1;subst c.
 exists a;split;[exact S|apply Euclid.join;assumption].
Qed.
