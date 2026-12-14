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
From Candidate.Round Require Import Mapped Charge Progress.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require Import ast.
Import panLang.
Definition d := strlit "d".
Definition condition := Cmp Lower
 (panLang.Shift Lsl (panLang.Const (n2w 1)) (Var Local d)) (Var Local lim) : exp 64.
Definition incD := Assign Local d (Op Add [Var Local d;panLang.Const (n2w 1)]) : prog 64.
Definition small v := exists w:word 64, v=ValWord w /\ w2n w<=63.
Definition logName := strlit "ceil_log2".
Definition maxName := strlit "max".
Local Transparent installed.
Lemma log_bind : FLOOKUP installed logName=binding guestFn_ceil_log2.
Proof. exact (eq_refl (binding guestFn_ceil_log2) <: FLOOKUP installed logName=binding guestFn_ceil_log2). Qed.
Lemma max_bind : FLOOKUP installed maxName=binding guestFn_max.
Proof. exact (eq_refl (binding guestFn_max) <: FLOOKUP installed maxName=binding guestFn_max). Qed.
Local Opaque installed.
Lemma exposed s z : eval s condition=Some (ValWord z) ->
 exists w, has d w s /\ w2n w<=63.
Proof.
 cbn [condition eval].
 destruct (FLOOKUP (locals s) d) as [[[w]| | ]|] eqn:E;try discriminate.
 unfold wordLang.word_sh. destruct (_ && _)%bool eqn:B;[discriminate|].
 intros _. exists w;split;[exact E|].
 change ((negb (w2n w=?0) && (64 <=? w2n w))%bool=false) in B.
 destruct (w2n w=?0) eqn:T;[apply N.eqb_eq in T;lia|].
 cbn [negb andb] in B. apply N.leb_gt in B;lia.
Qed.
Lemma rank_log : rank condition incD (fun s=>64-number d s) 64.
Proof.
 split;[intros;lia|]. intros s P (z&A&T&_).
 destruct (exposed _ _ A) as (w&W&L).
 assert (K:number d s=w2n w) by (unfold has in W;unfold number;rewrite W;reflexivity).
 split;[lia|]. intros r u E R.
 assert (Y:Motion.returns r) by (destruct r as [[]|];try contradiction;exact I).
 pose proof (proj2 (MotionProof.sound unitUp d incD true eq_refl w (dec_clock s) r u W E Y)) as U.
 unfold number at 1. unfold has in U. rewrite U.
 change (64-w2n (word_add w (n2w 1))<64-number d s).
 rewrite after_add;change (w2n (n2w 1:word 64)) with 1;unfold last;lia.
Qed.
Lemma log_bound : bound (routine guestFn_ceil_log2) 64.
Proof.
 cbn [routine guestFn_ceil_log2 body]. apply Mapped.bind.
 apply (Mapped.chain _ _ (64*(1+0)) 0).
 - apply (repeat_cost _ _ _ _ _ rank_log). apply leaf;exact I.
 - apply leaf;exact I.
Qed.
Theorem cost_log : callee logName 64.
Proof. exact (as_callee _ _ _ log_bind log_bound). Qed.
Lemma loop_out s r u : evaluate (While condition incD,s)=(r,u) ->
 (r=None /\ exists w,has d w u /\ w2n w<=63) \/ r=Some panSem.Error \/ r=Some panSem.TimeOut.
Proof.
 remember (clock s) as n eqn:N. revert s N.
 induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 intros s N E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s condition) as [[[w]| | ]|] eqn:A;try (injection E as R U;subst;auto).
 destruct (negb _) eqn:T.
 - destruct (clock s=?0) eqn:B;[injection E as R U;subst;auto|].
   rewrite fix_clock_evaluate in E. destruct (evaluate (incD,dec_clock s)) as [[v|] t] eqn:Q.
   + rewrite evaluate_unfold in Q;cbn [incD evaluate_body] in Q.
     destruct (eval (dec_clock s) (Op Add [Var Local d;panLang.Const (n2w 1)]));[destruct (is_valid_value _ _ _ _)|]; try discriminate Q;
      injection Q as X Z;subst v;injection E as R U;subst;auto.
   + pose proof (evaluate_clock _ _ _ _ Q). cbn [clock dec_clock set_clock] in *.
     apply N.eqb_neq in B. exact (IH (clock t) ltac:(lia) t eq_refl E).
 - injection E as R U;subst. left;split;[reflexivity|exact (exposed _ _ A)].
Qed.
Lemma log_result s v t :
 evaluate (routine guestFn_ceil_log2,s)=(Some (panSem.Return v),t) -> small v.
Proof.
 change (evaluate (Dec d One (panLang.Const (n2w 0))
    (Seq (While condition incD) (panLang.Return (Var Local d))),s)=(Some (panSem.Return v),t) -> small v).
 intros E. rewrite evaluate_unfold in E;cbn [evaluate_body eval] in E.
 destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (Seq _ _,_)) as [r u] eqn:Q. injection E as R T;subst r.
 rewrite evaluate_unfold in Q;cbn [evaluate_body] in Q. rewrite fix_clock_evaluate in Q.
 destruct (evaluate (While _ _,_)) as [r z] eqn:W.
 destruct (loop_out _ _ _ W) as [[-> [w [H B]]]|[-> | ->]];try discriminate Q.
 rewrite evaluate_unfold in Q;cbn [evaluate_body eval] in Q.
 unfold has in H;rewrite H in Q. destruct (_ <=? _);[|discriminate Q].
 injection Q as V U;subst v. exists w;auto.
Qed.
