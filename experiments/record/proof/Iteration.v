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
From Candidate.Round Require Import Mapped Under Contract Invoke.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (Q T:Next) (R S:Result) (e:exp 64).
Definition credit (J:N->Next) n t := exists m,m<n /\ J m t.
Lemma iterations (J:N->Next) e p b Q R :
 (forall n s,J n s -> eval s e=Some (ValWord (n2w 0)) -> Q s) ->
 (forall n s,J n s -> enabled e s -> 0<n /\ cert (dec_clock s) p b (credit J n) R) ->
 forall n s,J n s -> cert s (While e p) (n*(1+b)) Q R.
Proof.
 intros D A n. induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 intros s H r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:W;try (injection E as U V;subst;split;[lia|exact I]).
 destruct (negb _) eqn:G.
 - destruct (clock s=?0) eqn:B;[injection E as U V;subst;split;[cbn [clock empty_locals set_locals];lia|exact I]|].
   rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [z u] eqn:L.
   destruct (A _ _ H (ex_intro _ w (conj W (conj G B)))) as [P C].
   destruct (C _ _ L) as [K T]. cbn [clock dec_clock set_clock] in K.
   destruct z as [[| | | |v| | ]|];try contradiction;
    try (injection E as U V;subst;split;[nia|exact T]).
   destruct T as (m&U&V). destruct (IH _ U u V r t E);split;[nia|assumption].
 - apply Bool.negb_false_iff in G. apply bool_decide_spec in G;subst w.
   injection E as U V;subst. split;[lia|apply (D _ _ H W)].
Qed.
Lemma priced_step s p a b Q R :
 bound p a -> proper s -> a<=b ->
 (forall r t,evaluate (p,s)=(r,t) -> holds Q R r t) -> cert s p b Q R.
Proof.
 intros A C D B r t E. split;[|exact (B _ _ E)].
 specialize (A _ C). rewrite E in A;cbn [snd] in A;lia.
Qed.
Lemma adjacent s p a b Q R :
 under (fun t=> t=s) p a -> proper s -> a<=b ->
 (forall r t,evaluate (p,s)=(r,t) -> holds Q R r t) -> cert s p b Q R.
Proof.
 intros A C D B r t E. split;[|exact (B _ _ E)].
 specialize (A _ C eq_refl). rewrite E in A;cbn [snd] in A;lia.
Qed.
Definition still s t := memory t=memory s /\ globals t=globals s.
Lemma still_id s : still s s.
Proof. split;reflexivity. Qed.
Lemma still_join s t u : still s t -> still t u -> still s u.
Proof. unfold still;intros;intuition congruence. Qed.
Lemma assign_checked s x e q b Q R :
 (forall v,eval s e=Some v -> cert (set_var x v s) q b Q R) ->
 cert s (Seq (Assign Local x e) q) b Q R.
Proof.
 intros A. destruct (eval s e) as [v|] eqn:E.
 - eapply write_local;[exact E|exact (A _ eq_refl)].
 - apply invalid;intros r t L. rewrite evaluate_unfold in L;cbn [evaluate_body] in L.
   rewrite fix_clock_evaluate in L. rewrite evaluate_unfold in L;cbn [evaluate_body] in L.
   rewrite E in L;injection L as U V;subst;auto.
Qed.
Lemma operator s k xs v : eval s (Op k xs)=Some v -> exists w,v=ValWord w.
Proof.
 cbn [eval]. destruct (OPT_MMAP _ _) as [ws|];[|discriminate].
 destruct (list.EVERY _ _);[|discriminate].
 destruct (wordLang.word_op _ _);[|discriminate].
 intros E;injection E as E;subst;eexists;reflexivity.
Qed.
