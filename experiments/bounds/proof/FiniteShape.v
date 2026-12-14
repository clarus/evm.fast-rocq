From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.finite_maps Require Import alist.
From InitE.Target Require Import ReducedTypes ReducedStateOps Configuration ReferenceChoices.
From InitE.InitE Require Import MachineInitialization SubmissionModel.
From InitE.Guest Require Import HostMemory.
From Candidate Require Import FiniteHost FunSize Volume Frozen FreezeStep.
Open Scope N_scope.
Local Opaque volume.
Definition live (z s:riscv_state) :=
 (shell s=shell z \/ shell s=shell (theNone:riscv_state)) /\ NextFetch s=None.
Definition restore z (m:Mem) (g:Bank) (p d:Ports) :=
 riscv_state_c_PC_fupd (fun _=>p)
 (riscv_state_c_gpr_fupd (fun _=>g)
 (riscv_state_c_Skip_fupd (fun _=>d)
 (riscv_state_MEM8_fupd (fun _=>m) (writeNextFetch None z)))).
Definition decode (z:riscv_state) (x:Bits) : riscv_state*HostMemory :=
 let '(f,(m,(g,(p,(d,h))))) := x in
 (restore (if f then z else theNone) m g p d,h).
Lemma same_fetch s : NextFetch s=None ->
 update (riscv_state_procID s) None (riscv_state_c_NextFetch s)=riscv_state_c_NextFetch s.
Proof.
 intros A. apply functional_extensionality;intro i. unfold update.
 destruct (bool_decide _) eqn:E;[apply bool_decide_spec in E;subst;symmetry;exact A|reflexivity].
Qed.
Lemma rebuild s z : shell s=shell z -> NextFetch s=None ->
 restore z (riscv_state_MEM8 s) (riscv_state_c_gpr s) (riscv_state_c_PC s) (riscv_state_c_Skip s)=s.
Proof.
 intros A B. unfold shell in A. rewrite (same_fetch _ B) in A.
 destruct s,z. cbn in A.
 injection A as L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11. subst. reflexivity.
Qed.
Theorem universe z :
 exists l:list (riscv_state*HostMemory), count l = volume /\
   forall s h, live z s -> In (s,h) l.
Proof.
 destruct finite_bits as (xs&H&C). exists (map (decode z) xs).
 split;[rewrite mapped;exact C|]. intros s h [[E|E] N];apply in_map_iff.
 - exists (true,(riscv_state_MEM8 s,(riscv_state_c_gpr s,
    (riscv_state_c_PC s,(riscv_state_c_Skip s,h))))). split;[cbn [decode];rewrite (rebuild _ _ E N);reflexivity|apply H].
 - exists (false,(riscv_state_MEM8 s,(riscv_state_c_gpr s,
    (riscv_state_c_PC s,(riscv_state_c_Skip s,h))))). split;[cbn [decode];rewrite (rebuild _ _ E N);reflexivity|apply H].
Qed.
Lemma live_next z s : live z s -> riscvOk s=true -> riscvOk (riscvNext s)=true ->
 live z (riscvNext s).
Proof.
 intros [X _] A B. split.
 - destruct (after_step _ A) as [E|E];[rewrite E;assumption|right;assumption].
 - unfold riscvOk in B. rewrite !Bool.andb_true_iff in B.
   destruct B as ((((_&_) & P)&_)&_). apply bool_decide_spec in P. exact P.
Qed.
Lemma live_cache z s x y n : live z s -> live z (machineCacheInterference n (x,(y,s))).
Proof. exact (fun h=>h). Qed.
Lemma live_ffi z s xs ys n i bytes : live z s ->
 live z (machineFfiInterference xs ys n (i,(bytes,s))).
Proof.
 intro H. unfold machineFfiInterference. cbn [fst snd]. destruct (alist.ALOOKUP _ _).
 - unfold machineMmioReturn. destruct (bool_decide _);exact H.
 - exact H.
Qed.
