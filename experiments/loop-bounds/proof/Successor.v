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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances.
Implicit Types (r z:option (result 64)).

Lemma from_child p s q t r u :
 live p s -> edge p s q t -> proper t -> evaluate (q,t)=(r,u) -> good r -> live q t.
Proof. intros A B C D E. eapply sub;[exact A|exact B|exact C|exists r,u;split;assumption]. Qed.
Theorem next p s q t : live p s->edge p s q t->live q t.
Proof.
 intros A B. pose proof (ok _ _ A) as P.
 destruct (exact_run _ _ A) as (r&u&E&H).
 pose proof B as C. destruct B as
  [p q s|p q s t J|e p q s w W|x sh e p s v W J|e p s G|e p s z t G J L|
   k f xs s args p loc ret V D Z|x sh f xs q s args p loc ret V D Z|
   k id x q f xs s args p loc ret eid v sh t V D Z J F L I|x sh f xs q s args p loc ret v t V D Z J F].
 all: eapply (sub _ _ _ _ A C);[first [exact P|exact (proper_end _ _ _ _ J P)]|].
 all: rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 - rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[z|] t] eqn:J.
   + injection E as U T. subst r u. exists (Some z),t;split;assumption.
   + exists None,t;split;[exact J|exact normal].
 - rewrite fix_clock_evaluate,J in E. exists r,u;split;assumption.
 - rewrite W in E. destruct (negb _);exists r,u;split;assumption.
 - rewrite W in E. destruct (bool_decide _) eqn:T;[|reject E].
   destruct (evaluate (p,_)) as [z t] eqn:J0. injection E as U V;subst r u;exists z,t;split;assumption.
 - destruct G as (w&W&T&Z). rewrite W,T,Z,fix_clock_evaluate in E.
   destruct (evaluate (p,dec_clock s)) as [z t] eqn:J.
   exists z,t;split;[exact J|]. split;intro Y;subst z;injection E as U V;subst;destruct H;contradiction.
 - destruct G as (w&W&T&Z). rewrite W,T,Z,fix_clock_evaluate,J in E.
   destruct z as [[]|];try discriminate L;exists r,u;split;assumption.
 - rewrite V,D,Z,fix_clock_evaluate in E. fold (Meter.entry s loc) in E.
   destruct (evaluate (p,_)) as [z t] eqn:J. exists z,t;split;[exact J|].
   split;intro Y;subst z;injection E as U V1;subst;destruct H;contradiction.
 - rewrite V,D,Z,fix_clock_evaluate in E. fold (Meter.entry s loc) in E.
   destruct (evaluate (p,_)) as [z t] eqn:J. exists z,t;split;[exact J|].
   split;intro Y;subst z;injection E as U V1;subst;destruct H;contradiction.
 - rewrite V,D,Z,fix_clock_evaluate in E. fold (Meter.entry s loc) in E.
   rewrite J,F,L,I in E. exists r,u;split;assumption.
 - rewrite V,D,Z,fix_clock_evaluate in E. fold (Meter.entry s loc) in E.
   rewrite J,F in E. fold (Meter.later s x v t) in E.
   destruct (evaluate (q,Meter.later s x v t)) as [z y] eqn:Y.
   injection E as U T;subst r u. exists z,y;split;assumption.
Qed.
Theorem accessible p s : visited p s->live p s.
Proof. induction 1;[eapply start;eassumption|eapply next;eassumption]. Qed.
