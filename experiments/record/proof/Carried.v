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
From Candidate.Round Require Import Mapped WordData Contract Invoke ZeroCalls.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition written x f xs : prog 64 := Call (Some (Some (Local,x),None)) f xs.
Definition effects s f xs a u := forall b S,target s f xs b S -> S a u.
Definition update s x a u := set_var x a (set_locals (locals s) u).
Lemma direct s t x f xs : evaluate (written x f xs,s)=(None,t) ->
 exists a u,t=update s x a u /\ effects s f xs a u.
Proof.
 intros E;unfold written in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:G;[|discriminate E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|discriminate E].
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a| | ]|] u] eqn:F;try discriminate E.
 destruct (negb _);[discriminate E|]. destruct (is_valid_value _ _ _ _);[|discriminate E].
 injection E as E;subst t;exists a,u;split;[reflexivity|].
 intros b S A;exact (proj2 (A _ _ _ _ G L _ _ F)).
Qed.
Lemma action s t x sh f xs p : evaluate (DecCall x sh f xs p,s)=(None,t) ->
 exists a u v,t=restore x s v /\ effects s f xs a u /\
 (proper s->proper u) /\ evaluate (p,update s x a u)=(None,v).
Proof.
 intros E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:G;[|discriminate E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|discriminate E].
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a| | ]|] u] eqn:F;try discriminate E.
 destruct (_ && _)%bool;[|discriminate E].
 destruct (evaluate (p,_)) as [r v] eqn:K. injection E as U V;subst t r.
 exists a,u,v;split;[reflexivity|]. split;[|split;[intros H;exact (proper_end _ _ _ _ F H)|exact K]].
 intros b S A;exact (proj2 (A _ _ _ _ G L _ _ F)).
Qed.
Definition keeps x p := forall s t,evaluate (p,s)=(None,t) -> Frame.same x s t.
Lemma shrinks x p : motion unitUp x p=Some false ->
 forall s t w,has x w s->evaluate (p,s)=(None,t)->has x w t.
Proof. intros M s t w A E;exact (proj2 (MotionProof.sound _ _ _ _ M _ _ _ _ A E I)). Qed.
Lemma other x y a s : y<>x -> Frame.same x s (set_var y a s).
Proof.
 intro H;unfold Frame.same;cbn [set_var set_locals locals].
 rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
Lemma local_keep x y f xs : y<>x -> keeps x (written y f xs).
Proof.
 intros H s t E. destruct (direct _ _ _ _ _ E) as (a&u&->&_).
 exact (other x y a (set_locals (locals s) u) H).
Qed.
Lemma restored x y s t : x<>y -> Frame.same x t (restore y s t).
Proof.
 intro H;unfold Frame.same;cbn [restore set_locals locals].
 rewrite FLOOKUP_pan_res_var_thm;destruct (decide _);congruence.
Qed.
Lemma declared x y sh e p : y<>x -> keeps x p -> keeps x (Dec y sh e p).
Proof.
 intros H A s t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|discriminate E]. destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r u] eqn:F. injection E as U V;subst r t.
 exact (eq_trans (restored x y s u (not_eq_sym H)) (eq_trans (A _ _ F) (other _ _ _ _ H))).
Qed.
Lemma called x y sh f xs p : y<>x -> keeps x p -> keeps x (DecCall y sh f xs p).
Proof.
 intros H A s t E. destruct (action _ _ _ _ _ _ _ E) as (a&u&v&->&_&_&G).
 exact (eq_trans (restored x y s v (not_eq_sym H))
   (eq_trans (A _ _ G) (other x y a (set_locals (locals s) u) H))).
Qed.
Lemma seq x p q : keeps x p -> keeps x q -> keeps x (Seq p q).
Proof.
 intros A B s t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[r|] u] eqn:F;[discriminate E|].
 exact (eq_trans (B _ _ E) (A _ _ F)).
Qed.
Lemma base x p : preserves x p=true->keeps x p.
Proof. intros H s t E;exact (preserves_ok _ _ H _ _ _ E I). Qed.
Ltac conserve := first [apply base;reflexivity|apply local_keep;discriminate|
 apply declared;[discriminate|conserve]|apply called;[discriminate|conserve]|
 apply Carried.seq;[conserve|conserve]].
