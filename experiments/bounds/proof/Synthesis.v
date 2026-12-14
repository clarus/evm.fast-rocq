(** Exact one-tick semantics on the unmodified challenge machine.
    This includes FFI and cache steps. No assumption of a well-formed PC. *)
From Galette Require Import Base.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.semantics.ffi Require Import ffi.
From InitE.InitE Require Import SubmissionModel.
From InitE.Target Require Import ReducedTypes Configuration.
Open Scope N_scope.

Section Reduction.
Context {S Q F : Type}.
Definition stable (mc : machine_config 64 S Q) :=
 set_next_interfer (shift_seq 1 (next_interfer mc)) mc = mc /\
 set_ffi_interfer (shift_seq 1 (ffi_interfer mc)) mc = mc /\
 set_ccache_interfer (shift_seq 1 (ccache_interfer mc)) mc = mc.
Definition followResult (mc : machine_config 64 S Q) k
 (res : machine_result * (S * ffi_state F)) :=
 match res with
 | (TimeOut,(u,io)) => evaluate mc io k u
 | r => r
 end.

(* The case split follows the proof of targetProps.evaluate_body_rel. *)
Ltac split_steps :=
  repeat match goal with
         | |- context [match ?x with _ => _ end] =>
             lazymatch x with
             | context [match _ with _ => _ end] => fail
             | _ => let E := fresh "E" in destruct x eqn:E
             end
         | |- context [if classical_dec ?p then _ else _] =>
             let E := fresh "E" in destruct (classical_dec p) as [E|E]
         end; cbn beta iota zeta.
Theorem one_tick (mc : machine_config 64 S Q) (io : ffi_state F) s k :
 stable mc ->
 evaluate mc io (N.succ k) s = followResult mc k (evaluate mc io 1 s).
Proof.
 intros (A&B&C).
 rewrite evaluate_eqn, (proj2 (N.eqb_neq (N.succ k) 0)) by lia.
 replace (N.succ k - 1) with k by lia.
 rewrite (evaluate_eqn mc io 1 s).
 change (evaluate_body (fun c f m => evaluate c f k m) mc io s =
   followResult mc k (evaluate_body (fun _ f m => (TimeOut,(m,f))) mc io s)).
 unfold evaluate_body, apply_oracle. split_steps;
 try rewrite A; try rewrite B; try rewrite C; reflexivity.
Qed.
End Reduction.

Theorem challenge_stable sub : stable (machineConfig sub).
Proof. repeat split;reflexivity. Qed.

Section Exact.
Context {F : Type} (sub : Submission).
Let mc := machineConfig sub.
Definition One (io : ffi_state F) s u out :=
 evaluate mc io 1 s = (TimeOut,(u,out)).
Definition EndAt (io : ffi_state F) s result post fin :=
 evaluate mc io 1 s = (Halt result,(post,fin)).
Inductive Chain : ffi_state F -> riscv_state -> N -> ffi_state F -> riscv_state -> Prop :=
| zero io s : Chain io s 0 io s
| tick io s t io' n u fin :
 One io s t io' -> Chain io' t n fin u -> Chain io s (N.succ n) fin u.

Lemma chain_eval io s n out u : Chain io s n out u ->
 forall k, evaluate mc io (k+n) s = evaluate mc out k u.
Proof.
 intros P. induction P; intro k; [rewrite N.add_0_r; reflexivity|].
 rewrite N.add_succ_r,one_tick by apply challenge_stable.
 unfold One in H. rewrite H. exact (IHP k).
Qed.
Lemma chain_join io s n mid t m out u :
 Chain io s n mid t -> Chain mid t m out u -> Chain io s (n+m) out u.
Proof.
 intros P. induction P; intro Hm; [exact Hm|].
 rewrite N.add_succ_l. eapply tick; eauto.
Qed.
Theorem chain_iff io s n out u :
 Chain io s n out u <-> evaluate mc io n s = (TimeOut,(u,out)).
Proof.
 split.
 - intros P. exact (chain_eval _ _ _ _ _ P 0).
 - revert io s. induction n using N.peano_ind; intros io s.
   + rewrite evaluate_eqn. intro E. injection E as A B; subst; constructor.
   + rewrite one_tick by apply challenge_stable.
     destruct (evaluate mc io 1 s) as [r [t f]] eqn:G. destruct r; try discriminate.
     intro H. eapply tick; [exact G|apply IHn; exact H].
Qed.
Theorem first_halt io s k result post fin :
 evaluate mc io k s = (Halt result,(post,fin)) <->
 exists n t out, Chain io s n out t /\ EndAt out t result post fin /\ n < k.
Proof.
 split.
 - revert io s. induction k using N.peano_ind; intros io s.
   + rewrite evaluate_eqn; discriminate.
   + rewrite one_tick by apply challenge_stable.
     destruct (evaluate mc io 1 s) as [r [t f]] eqn:G.
     destruct r; try discriminate.
     * intro E. injection E as R P T; subst. exists 0,s,io. split; [constructor|].
       split; [exact G|lia].
     * intro E. destruct (IHk f t E) as (n&w&out&H&A&B).
       exists (N.succ n),w,out. split; [eapply tick;eassumption|split; [exact A|lia]].
 - intros (n&t&out&H&A&B).
   eapply evaluate_clock_le with (k1:=1+n); [rewrite (chain_eval _ _ _ _ _ H);exact A|discriminate|lia].
Qed.
End Exact.
Print Assumptions first_halt.

From InitE.Guest Require Import GasLimit.
From InitE.InitE Require Import Challenge NatE Observations SourceSemantics.
From Candidate Require Import Finite.

Definition AllPrefixes sub b :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall o e, sourceBehaviour i = Terminate o e -> coveredOutcome o ->
 forall n f s, Chain sub (sourceFfi i) (initialState sub i) n f s -> n < b.
Theorem prefix_iff sub b : Certificate sub infinity ->
 (Certificate (priced sub b) (finite b) <-> AllPrefixes sub b).
Proof.
 intros P. rewrite finite_iff by exact P. split.
 - intros H i G o e T C n f s A.
   specialize (H i G o e T C).
   destruct (evaluate (machineConfig sub) (sourceFfi i) b (initialState sub i))
      as [r [post fin]] eqn:E.
   apply (chain_iff _ _ _ _ _ _) in A.
   destruct (N.lt_ge_cases n b); [assumption|].
   rewrite (evaluate_clock_le _ _ b n _ _ _ _ E H ltac:(lia)) in A.
   injection A as R _ _. exact (False_rect _ (H R)).
 - intros H i G o e T C.
   destruct (evaluate (machineConfig sub) (sourceFfi i) b (initialState sub i))
      as [r [post fin]] eqn:E.
   cbn [fst]. intro R. subst r.
   pose proof (H i G o e T C b fin post (proj2 (chain_iff _ _ _ _ _ _) E)). lia.
Qed.
Print Assumptions prefix_iff.
