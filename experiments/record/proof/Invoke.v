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
From Candidate.Round Require Import Mapped Contract.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (Q T:Next) (R S:Result) (e:exp 64).
Definition target s f xs a R :=
 forall args p loc ret, OPT_MMAP (eval s) xs=Some args ->
 lookup_code (code s) f args=Some (p,(loc,ret)) ->
 cert (set_locals loc (dec_clock s)) p a (fun _=>True) R.
Lemma target_ok s f xs a R :
 proper s ->
 (forall args p loc ret, OPT_MMAP (eval s) xs=Some args ->
 lookup_code installed f args=Some (p,(loc,ret)) ->
 cert (set_locals loc (dec_clock s)) p a (fun _=>True) R) ->
 target s f xs a R.
Proof. unfold target;intros C;rewrite (proj1 C);auto. Qed.
Lemma call s f xs a b x sh p S Q R :
 target s f xs a S ->
 (forall v t,S v t -> cert (set_var x v (set_locals (locals s) t)) p b
   (fun u=>Q (restore x s u)) (fun w u=>R w (restore x s u))) ->
 cert s (DecCall x sh f xs p) (1+a+b) Q R.
Proof.
 intros A B r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:C;[|injection E as U V;subst;split;[lia|exact I]].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|injection E as U V;subst;split;[lia|exact I]].
 destruct (clock s=?0);[injection E as U V;subst;split;[cbn [clock empty_locals set_locals];lia|exact I]|].
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [z u] eqn:G.
 destruct (A _ _ _ _ C L _ _ G) as [H D]. cbn [clock dec_clock set_locals set_clock] in H.
 destruct z as [[| | | |v| | ]|];try (injection E as U V;subst;split;[cbn [clock empty_locals set_locals];lia|exact I]).
 destruct (_ && _)%bool;[|injection E as U V;subst;split;[lia|exact I]].
 destruct (evaluate (p,_)) as [y i] eqn:J. injection E as U V;subst r t.
 destruct (B v u D _ _ J) as [P K]. cbn [clock set_var set_locals] in P. split.
 - cbn [clock set_locals];lia.
 - destruct y as [[]|];exact K.
Qed.
Lemma invoke s f xs a S Q R : target s f xs a S ->
 (forall v t,S v t -> Q (set_locals (locals s) t)) ->
 cert s (Call (Some (None,None)) f xs) (1+a) Q R.
Proof.
 intros A B r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:C;[|injection E as U V;subst;split;[lia|exact I]].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|injection E as U V;subst;split;[lia|exact I]].
 destruct (clock s=?0);[injection E as U V;subst;split;[cbn [clock empty_locals set_locals];lia|exact I]|].
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [z u] eqn:G.
 destruct (A _ _ _ _ C L _ _ G) as [H D]. cbn [clock dec_clock set_locals set_clock] in H.
 destruct z as [[| | | |v| | ]|];try (injection E as U V;subst;split;[cbn [clock empty_locals set_locals];lia|exact I]).
 destruct (negb _);injection E as U V;subst;split;try (cbn [clock set_locals];lia);[exact I|exact (B _ _ D)].
Qed.
Lemma invoke_then s f xs a b S q Q R : target s f xs a S ->
 (forall v t,S v t -> cert (set_locals (locals s) t) q b Q R) ->
 cert s (Seq (Call (Some (None,None)) f xs) q) (1+a+b) Q R.
Proof.
 intros A B. eapply (Contract.seq _ _ _ _ _ (fun u=>exists v t,S v t /\ u=set_locals (locals s) t)).
 - eapply invoke;[exact A|]. intros v t H;exists v,t;auto.
 - intros u (v&t&H&->). exact (B _ _ H).
Qed.
Lemma assign s k x e a b Q R : eval s e=Some a -> Q (set_kvar k x a s) ->
 cert s (Assign k x e) b Q R.
Proof.
 intros A B r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite A in E. destruct (is_valid_value _ _ _ _);injection E as U V;subst;
 split;first [destruct k;cbn [set_kvar clock set_var set_global set_locals set_globals];lia|exact B|exact I].
Qed.
Lemma write_local s x e a q b Q R : eval s e=Some a ->
 cert (set_var x a s) q b Q R -> cert s (Seq (Assign Local x e) q) b Q R.
Proof.
 intros A B. eapply (Contract.seq _ _ _ 0 b (fun t=> t=set_var x a s)).
 - eapply assign;[exact A|reflexivity].
 - intros t ->. exact B.
Qed.
Lemma write_global s x e a q b Q R : eval s e=Some a ->
 cert (set_global x a s) q b Q R -> cert s (Seq (Assign Global x e) q) b Q R.
Proof.
 intros A B. eapply (Contract.seq _ _ _ 0 b (fun t=>t=set_global x a s)).
 - eapply assign;[exact A|reflexivity].
 - intros t ->. exact B.
Qed.
