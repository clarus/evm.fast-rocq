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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Buffers WordData Contract Under Iteration CopySpan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition left a s := 1+room (observed s (Op Add [ref a;ref ix])) 8.
Definition charge_to a p :=
 forall s r t,proper s->evaluate (p,s)=(r,t)->
 clock s<=left a s+clock t /\ (r=None->left a t+clock s<=left a s+clock t).
Lemma one a p : (forall s r t,evaluate (p,s)=(r,t)->clock s=clock t /\ (r=None->s=t)) ->
 charge_to a p.
Proof.
 intros A s r t _ E. destruct (A _ _ _ E) as [H D]. split;[lia|intros ->;rewrite (D eq_refl);lia].
Qed.
Lemma no_op a : charge_to a Skip.
Proof. apply one;intros s r t E;rewrite evaluate_unfold in E;injection E as U V;subst;auto. Qed.
Lemma ending a e : charge_to a (panLang.Return e).
Proof.
 apply one;intros s r t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);[destruct (_ <=? _)|];injection E as U V;subst;split;solve [reflexivity|discriminate].
Qed.
Lemma chain a p q : charge_to a p -> charge_to a q -> charge_to a (Seq p q).
Proof.
 intros A B s r t C E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[v|] u] eqn:F.
 - injection E as R T;subst;exact (A _ _ _ C F).
 - pose proof (proj2 (A _ _ _ C F) eq_refl).
   destruct (B _ _ _ (proper_end _ _ _ _ F C) E) as [K L];split;[lia|intro G;specialize (L G);lia].
Qed.
Lemma choose a e p q : charge_to a p -> charge_to a q -> charge_to a (If e p q).
Proof.
 intros A B s r t C E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (injection E as U V;subst;split;[lia|discriminate]).
 destruct (negb _);[exact (A _ _ _ C E)|exact (B _ _ _ C E)].
Qed.
Lemma decrease a d : lo<=a<hi -> 8<=d -> room (a+d) 8<room a 8.
Proof.
 intros H D;apply (N.le_lt_trans _ (room (a+8) 8));[|apply room_drop;lia].
 unfold room;apply N.div_le_mono;lia.
Qed.
Lemma length s d w : eval s (chunk d)=Some (ValWord w) -> exists z,has lim z s.
Proof.
 intros H. cbn [chunk eval] in H.
 destruct (FLOOKUP (locals s) lim) as [[[z]| | ]|] eqn:E;try discriminate H.
 exists z;exact E.
Qed.
Lemma loop a p d :
 8<=d<=hi -> touch p (Op Add [ref a;ref ix]) ->
 motion unitUp a p=Some false -> motion (Plus (n2w d)) ix p=Some true ->
 motion unitUp lim p=Some false ->
 charge emptyTable p=Some 0 -> charge_to a (While (chunk d) p).
Proof.
 intros [L H] T M N Z B s r t C E. remember (clock s) as k eqn:J;revert s J C E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J C E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s (chunk d)) as [[[w]| | ]|] eqn:G;try (injection E as U V;subst;split;[lia|discriminate]).
 destruct (negb _) eqn:K;[|injection E as U V;subst;split;lia].
 destruct (clock s=?0) eqn:X;[injection E as U V;subst;cbn [empty_locals set_locals clock];split;[lia|discriminate]|].
 assert (P:enabled (chunk d) s) by (exists w;auto).
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [z u] eqn:F.
 pose proof (from_cost _ _ (charge_sound installed _ none_ok _ _ B) (dec_clock s) C) as Q.
 rewrite F in Q;cbn [clock snd dec_clock set_clock] in Q.
 pose proof (evaluate_clock _ _ _ _ F) as A. cbn [clock dec_clock set_clock] in A.
 apply N.eqb_neq in X.
 destruct (length _ _ _ G) as [n D].
 destruct z as [[]|];try (injection E as R U;subst;unfold left;split;[lia|discriminate]);
 try (pose proof (proj1 (MotionProof.sound _ _ _ _ Z _ (dec_clock s) _ _ D F I)) as J';discriminate J').
 destruct (Affine.step (chunk d) p _ d H T
   (sum_shifts _ _ _ _ _ (fixed_var _ _ M) (shift_var _ _ _ N)) s C P _ _ F I) as [A1 A2].
 unfold observed,dec_clock in A1,A2;rewrite !eval_set_clock in A1,A2.
 assert (Y:left a u<left a s).
 { unfold left,observed. rewrite A2. apply N.add_lt_mono_l,decrease;assumption. }
 destruct (IH (clock u) ltac:(lia) u eq_refl (proper_end _ _ _ _ F C) E) as [Y1 Y2].
 split;[lia|intro R;specialize (Y2 R);lia].
Qed.
