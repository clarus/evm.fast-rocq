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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards WordData MoreCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Implicit Types (Q:Next) (R:Result).
Lemma handled s f xs a id y p b Q R :
 proper s -> target s f xs a any ->
 (forall t v,proper t -> cert (set_var y v (set_locals (locals s) t)) p b Q R) ->
 (forall t,proper t -> Q (set_locals (locals s) t)) ->
 cert s (Call (Some (None,Some (id,(y,p)))) f xs) (1+a+b) Q R.
Proof.
 intros P A B K r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:C;[|injection E as U V;subst;split;[lia|exact I]].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|injection E as U V;subst;split;[lia|exact I]].
 destruct (clock s=?0);[injection E as U V;subst;split;[cbn [clock empty_locals set_locals];lia|exact I]|].
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [z u] eqn:G.
 pose proof (proper_end _ _ _ _ G P) as H.
 destruct (A _ _ _ _ C L _ _ G) as [D X]. cbn [clock dec_clock set_locals set_clock] in D.
 destruct z as [[| | | |v| | ]|];try (injection E as U V;subst;split;[cbn [clock empty_locals set_locals];lia|exact I]).
 - destruct (negb _);injection E as U V;subst;split;try (cbn [clock set_locals];lia);[exact I|apply K,H].
 - destruct (bool_decide _);[|injection E as U V;subst;split;[cbn [clock empty_locals set_locals];lia|exact I]].
   destruct (FLOOKUP _ _);[|injection E as U V;subst;split;[lia|exact I]].
   destruct (_ && _)%bool;[|injection E as U V;subst;split;[lia|exact I]].
   destruct (B u _ H _ _ E) as [J V]. cbn [clock set_var set_locals] in J.
   split;[lia|exact V].
Qed.
Lemma raised s f e b Q R : cert s (Raise f e) b Q R.
Proof.
 intros r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (FLOOKUP _ _);[|injection E as U V;subst;split;[lia|exact I]].
 destruct (eval s e);[|injection E as U V;subst;split;[lia|exact I]].
 destruct (_ && _)%bool;injection E as U V;subst;split;[cbn [clock empty_locals set_locals];lia|exact I|lia|exact I].
Qed.
Lemma arbitrary_ret s e b Q : cert s (panLang.Return e) b Q any.
Proof.
 destruct (eval s e) as [a|] eqn:E;[eapply Contract.done;[exact E|exact I]|].
 apply invalid;intros r t L. rewrite evaluate_unfold in L;cbn [evaluate_body] in L.
 rewrite E in L;injection L as U V;subst;auto.
Qed.
Definition markName := strlit "scratch_mark".
Definition releaseName := strlit "scratch_release".
Definition good (a:v 64) s := proper s.
Lemma mark s : proper s -> target s markName [] 0 good.
Proof.
 intros C. apply target_ok;[exact C|]. intros args p loc ret A L.
 unfold lookup_code,markName in L. rewrite code_scratch_mark in L.
 change (binding guestFn_scratch_mark) with (Some (([]:list (varname * shape)),(routine guestFn_scratch_mark,One))) in L.
 cbn beta iota in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q U K;subst. intros r t G. split.
 - rewrite evaluate_unfold in G;cbn [evaluate_body] in G.
   destruct (eval _ _);[destruct (_ <=? _)|];injection G as U V;subst;
   cbn [clock empty_locals set_locals];lia.
 - pose proof (proper_end _ _ _ _ G C) as D. rewrite evaluate_unfold in G;cbn [evaluate_body] in G.
   destruct (eval _ _);[destruct (_ <=? _)|];injection G as U V;subst;try exact I;exact D.
Qed.
Lemma release s e : proper s -> target s releaseName [e] 0 any.
Proof.
 intros C. apply target_ok;[exact C|]. intros args p loc ret A L.
 unfold lookup_code,releaseName in L. rewrite code_scratch_release in L.
 change (binding guestFn_scratch_release) with
  (Some ([(strlit "m",One)],(routine guestFn_scratch_release,One))) in L.
 cbn beta iota in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q U K;subst. cbn [routine guestFn_scratch_release body].
 match goal with |- cert ?st (Seq (Assign _ _ ?src) _) _ _ _ =>
  destruct (eval st src) as [v|] eqn:E
 end.
 - eapply write_global;[exact E|apply arbitrary_ret].
 - apply invalid;intros r t G. rewrite evaluate_unfold in G;cbn [evaluate_body] in G.
   rewrite fix_clock_evaluate in G;rewrite evaluate_unfold in G;cbn [evaluate_body] in G.
   rewrite E in G;injection G as U K;subst;auto.
Qed.
