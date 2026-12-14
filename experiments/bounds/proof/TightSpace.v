From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.list.src Require Import list.
From Galette.cakeml.compiler.encoders.asm Require Import asmProps.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.semantics.ffi Require Import ffi.
From InitE.InitE Require Import MachineInitialization SubmissionModel SourceSemantics.
From InitE.Guest Require Import HostMemory.
From InitE.Target Require Import ReducedTypes Configuration.
From Candidate Require Import Synthesis FiniteShape.
Open Scope N_scope.
From InitE.InitE Require Import Parameters.
From Candidate Require Import FiniteHost FunSize Volume StepLink HostTrace Orbit.
From Candidate Require Import MemoryUse.
From Candidate Require Import Cardinality TotalHost.
Definition extent := 2^251256143873.
Local Opaque extent.
Definition unpack (m:Mem) : HostMemory :=
 fun a=>if classical_dec (submissionSharedDomain a) then Some (m a) else None.
Definition pack (h:HostMemory) : Mem := fun a=>match h a with Some b=>b|None=>n2w 0 end.
Lemma codec h : total h -> unpack (pack h)=h.
Proof.
 intros [M U]. apply functional_extensionality;intro a.
 unfold unpack,pack. destruct (classical_dec _) as [X|X];[|symmetry;apply M,X].
 specialize (U a X). destruct (h a);congruence.
Qed.
Lemma exposed : cover total (256^134283264).
Proof.
 destruct (word_size 8) as (vs&V&L).
 exists (map unpack (variants (n2w 0) hostKeys vs (fun _=>n2w 0))). split.
 - intros h H. apply in_map_iff. exists (pack h). split;[apply codec,H|].
   apply varying;[exact V|]. intros a A. unfold pack. rewrite (proj1 H a);[reflexivity|].
   intro X;apply A;exact (has_host _ X).
 - rewrite mapped. etransitivity;[apply variant_count|]. rewrite L,host_count;reflexivity.
Qed.
Lemma arithmetic : 2 * (256^31272665088 * (((2^64)^32)^256 * ((2^64)^256 * ((2^64)^256 * 256^134283264))))=extent.
Proof.
 change (2^1 * ((2^8)^31272665088 * (((2^64)^32)^256 * ((2^64)^256 * ((2^64)^256 * (2^8)^134283264))))=extent).
 repeat rewrite <- N.pow_mul_r. repeat rewrite <- N.pow_add_r. reflexivity.
Qed.
Definition good sub z : Bits->Prop :=
 both unrestricted (both (fixed sub z) (both unrestricted (both unrestricted (both unrestricted total)))).
Lemma available sub z : cover (good sub z) extent.
Proof.
 rewrite <- arithmetic. exact (combine _ _ _ _ (ordinary _ flag_size) (combine _ _ _ _ (writable sub z)
 (combine _ _ _ _ (ordinary _ bank_size) (combine _ _ _ _ (ordinary _ port_size)
 (combine _ _ _ _ (ordinary _ port_size) exposed))))).
Qed.
Theorem reachable sub z :
 exists l:list (riscv_state*HostMemory), count l = extent /\
   forall s h, live z s -> kept sub z s -> total h -> In (s,h) l.
Proof.
 destruct (available sub z) as (xs&H&C). exists (map (decode z) xs).
 split;[rewrite mapped;exact C|]. intros s h [[E|E] N] M L;apply in_map_iff.
 - exists (true,(riscv_state_MEM8 s,(riscv_state_c_gpr s,
    (riscv_state_c_PC s,(riscv_state_c_Skip s,h))))). split;[cbn [decode];rewrite (rebuild _ _ E N);reflexivity|].
   apply H. repeat first [exact L|exact M|split].
 - exists (false,(riscv_state_MEM8 s,(riscv_state_c_gpr s,
    (riscv_state_c_PC s,(riscv_state_c_Skip s,h))))). split;[cbn [decode];rewrite (rebuild _ _ E N);reflexivity|].
   apply H. repeat first [exact L|exact M|split].
Qed.
