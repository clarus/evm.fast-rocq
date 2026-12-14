(** On the program side of the machine dispatch the successful continuation
    of evaluate at fuel one has exactly the PC projected by ReducedStep. *)
From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.cakeml.compiler.encoders.asm Require Import asmProps.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.cakeml.semantics.ffi Require Import ffi.
From InitE.InitE Require Import SubmissionModel BaselineArtifactLayout.
From InitE.Target Require Import ReducedTypes ReducedStep ReducedStateOps ReducedUpperJump ReducedMemory ReducedMode Configuration.
From Candidate Require Import Flow Potentials Synthesis.
Open Scope N_scope.

Definition program {S Q} (c : machine_config 64 S Q) s :=
 get_pc c.(target) s IN (c.(prog_addresses) DIFF set c.(ffi_entry_pcs)).
Lemma ordinary {S Q F} (c : machine_config 64 S Q) (io : ffi_state F) s t out :
 program c s -> evaluate c io 1 s = (TimeOut,(t,out)) ->
 t = next_interfer c 0 (next c.(target) s) /\ out = io.
Proof.
 intros P. rewrite evaluate_eqn. change
 (evaluate_body (fun _ f m => (TimeOut,(m,f))) c io s = (TimeOut,(t,out)) -> t = next_interfer c 0 (next c.(target) s) /\ out = io).
 unfold program in P. unfold evaluate_body, apply_oracle.
 destruct (classical_dec (_ IN _)); [|contradiction].
 destruct (classical_dec (encoded_bytes_in_mem _ _ _ _)); [|discriminate].
 cbv zeta. destruct (classical_dec _); [|discriminate]. intro H.
 injection H as H1 H2. auto.
Qed.
Definition here pc s := PC s = n2w (nativePc + pc).
Definition live {F} sub (io : ffi_state F) pc f s t :=
 here pc s /\ program (machineConfig sub) s /\ regular f /\ instruction_at s f /\
 (exists w, NextRISCV s = Some w) /\ One sub io s t io.

Lemma actual {F} sub (io : ffi_state F) pc f s t :
 live sub io pc f s t -> NextRISCV s = Some t.
Proof.
 intros (_&P&_&_&[w W]&O).
 pose proof (ordinary _ _ _ _ _ P O) as [E _].
 change (t = riscvNext s) in E. unfold riscvNext in E. rewrite W in E.
 subst t. exact W.
Qed.
Lemma projected {F} sub (io : ffi_state F) pc f s t :
 live sub io pc f s t -> f <> Indirect ->
 (stride s t = 4 /\ (f = Next \/ exists d, f = Test d)) \/
 (f = Jump (stride s t) \/ f = Test (stride s t)).
Proof.
 intro H. pose proof (actual _ _ _ _ _ _ H) as E.
 destruct H as (_&_&R&A&_). exact (step_cases _ _ _ A E R).
Qed.
