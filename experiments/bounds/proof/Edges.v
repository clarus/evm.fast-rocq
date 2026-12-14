From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From InitE.Target Require Import ReducedTypes ReducedDecode ReducedStateOps
 ReducedMode ReducedUpperJump ReducedRegisterALU ReducedImmediateALU ReducedBranch
 ReducedSetLess ReducedShift ReducedMultiply ReducedDivide ReducedMemory ReducedLoad
 ReducedStore ReducedSignals ReducedStep.
From Candidate Require Import Flow.
Open Scope N_scope.

Definition step_edge (f : flow) (x y : word 64) :=
 match f with
 | Next => y = word_add x (n2w 4)
 | Test d => y = word_add x (n2w 4) \/ y = word_add x (n2w d)
 | Jump d => y = word_add x (n2w d)
 | _ => True
 end.

Definition destination (s : riscv_state) : option (word 64) :=
 match NextFetch s with
 | None => Some (word_add (PC s) (Skip s))
 | Some (BranchTo a) => Some a
 | _ => None
 end.
Lemma dest_reg s r v : destination (writeGPR v r s) = destination s.
Proof. unfold writeGPR; destruct (negb _); reflexivity. Qed.
Lemma pc_reg s r v : PC (writeGPR v r s) = PC s.
Proof. unfold writeGPR; destruct (negb _); reflexivity. Qed.
Lemma dest_store a b n s : destination (rawWriteData a b n s) = destination s.
Proof.
 unfold rawWriteData; cbv zeta.
 destruct (_ =? 0); [reflexivity|]. destruct (_ <=? _); reflexivity.
Qed.
Lemma nfetch_set a s : NextFetch (writeNextFetch a s) = a.
Proof.
 unfold NextFetch,writeNextFetch; cbn [riscv_state_c_NextFetch_fupd riscv_state_c_NextFetch riscv_state_procID].
 unfold update. rewrite (proj2 (bool_decide_spec _) eq_refl). reflexivity.
Qed.
Lemma dest_branch a s : destination (branchTo a s) = Some a.
Proof. unfold destination,branchTo; rewrite nfetch_set; reflexivity. Qed.
Lemma dest_trap e a s : destination (signalAddressException e a s) = None.
Proof. unfold destination,signalAddressException,setTrap; rewrite nfetch_set; reflexivity. Qed.

Theorem run_edge i s y :
 in32BitMode s = (false,s) -> NextFetch s = None -> Skip s = n2w 4 ->
 destination (Run i s) = Some y -> step_edge (project i) (PC s) y.
Proof.
 intros M H K.
 assert (D : destination s = Some (word_add (PC s) (n2w 4))).
 { unfold destination; rewrite H,K; reflexivity. }
 destruct i as [a|a|a| | |a|a|a|a| |]; try (intros; exact I);
 destruct a; try (intros; exact I);
 repeat match goal with p : (_ * _)%type |- _ => destruct p end;
 cbn [Run project step_edge dfnADDI dfnANDI dfnORI dfnXORI dfnLUI dfnAUIPC
 dfnADD dfnAND dfnOR dfnSLTU dfnSUB dfnXOR dfnLD dfnLBU dfnMUL dfnMULHU
 dfnSLL dfnSLLI dfnSRAI dfnSRL dfnSRLI dfnSD dfnSB dfnBEQ dfnBGE dfnBGEU
 dfnBLT dfnBLTU dfnBNE dfnJAL branchOperands loadAt storeAt translateAddr fst];
 repeat rewrite M; cbn [andb loadAt storeAt translateAddr fst];
 try rewrite dest_reg; try rewrite dest_store; try rewrite D; try congruence.
 all: try unfold branchOperands; repeat rewrite M; repeat match goal with |- context[if ?b then _ else _] => destruct b end;
 try rewrite dest_trap; try rewrite dest_branch; try rewrite D; unfold disp;
 try rewrite n2w_w2n; intros E; try discriminate; try (injection E as E; subst; auto).
Qed.

Lemma pc_after_update x s u : update_pc x s = Some u -> PC u = x.
Proof.
 unfold update_pc; intros E; injection E as E; subst u.
 unfold PC; cbn [riscv_state_c_PC_fupd riscv_state_c_PC riscv_state_procID].
 unfold update; rewrite (proj2 (bool_decide_spec _) eq_refl); reflexivity.
Qed.
Lemma after_fetch_edge s t raw u :
 Fetch s = (Word raw,t) -> in32BitMode t = (false,t) ->
 NextFetch t = None -> Skip t = n2w 4 ->
 NextRISCV s = Some u -> step_edge (project (Decode raw)) (PC t) (PC u).
Proof.
 intros A B C D. unfold NextRISCV. rewrite A; cbn [DecodeAny].
 destruct (negb _); [discriminate|].
 intro H. apply run_edge; [assumption|assumption|assumption|].
 unfold destination.
 destruct (NextFetch (Run (Decode raw) t)) as [[addr|trap]|] eqn:NF; try discriminate;
 rewrite (pc_after_update _ _ _ H); reflexivity.
Qed.
Definition bytes_here (s : riscv_state) a b c d :=
 let get := fun n => riscv_state_MEM8 s (word_add (PC s) (n2w n)) in
 get 0 = a /\ get 1 = b /\ get 2 = c /\ get 3 = d.
Theorem machine_edge s u a b c d :
 bytes_here s a b c d -> in32BitMode (writeSkip (n2w 4) s) = (false,writeSkip (n2w 4) s) ->
 NextFetch s = None -> NextRISCV s = Some u -> step_edge (class4 a b c d) (PC s) (PC u).
Proof.
 intros (A&B&C&D) M H E. unfold class4.
 destruct (fcp_index a 1 && fcp_index a 0) eqn:K; [|exact I].
 apply (after_fetch_edge s (writeSkip (n2w 4) s) (quad a b c d) u).
 - unfold Fetch,translateAddr; cbn [fst]. unfold rawReadInst.
   pose proof A as A0. rewrite (proj1 WORD_ADD_0) in A0. rewrite A0,K.
   cbn [writeSkip riscv_state_c_Skip_fupd riscv_state_MEM8].
   rewrite A,B,C,D. reflexivity.
 - exact M.
 - exact H.
 - unfold Skip,writeSkip; cbn [riscv_state_c_Skip_fupd riscv_state_c_Skip riscv_state_procID].
   unfold update; rewrite (proj2 (bool_decide_spec _) eq_refl); reflexivity.
 - exact E.
Qed.
Print Assumptions machine_edge.
