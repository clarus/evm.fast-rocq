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
Definition room : N :=
 2 * (256^31272665088 * (((2^64)^32)^256 * ((2^64)^256 * ((2^64)^256 * 257^134283264)))).
Local Opaque room.
Definition cover {X:Type} (P:X->Prop) n :=
 exists l:list X, (forall x,P x -> In x l) /\ count l=n.
Definition unrestricted {X:Type} : X->Prop := fun _=>True.
Lemma ordinary {X:Type} n : size X n -> cover (@unrestricted X) n.
Proof. intros (l&L&N);exists l;auto. Qed.
Definition both {X Y} (P:X->Prop) (Q:Y->Prop) (p:X*Y) := P (fst p) /\ Q (snd p).
Lemma combine {X Y} (P:X->Prop) (Q:Y->Prop) a b :
 cover P a -> cover Q b -> cover (both P Q) (a*b).
Proof.
 intros (l&H&E) (r&G&F). exists (flat_map (fun x=>map (pair x) r) l).
 split.
 - intros [x y] [M N]. apply in_flat_map. exists x;split;[apply H,M|apply in_map,G,N].
 - rewrite (same_length _ _ b);[rewrite E;reflexivity|intros;rewrite mapped;exact F].
Qed.
Definition fixed sub z (m:Mem) := forall a,~programDomain sub a -> m a=riscv_state_MEM8 z a.
Lemma writable sub z : cover (fixed sub z) (256^31272665088).
Proof.
 destruct (word_size 8) as (vs&V&L).
 exists (variants (n2w 0) writeKeys vs (riscv_state_MEM8 z)). split.
 - intros m H. apply varying;[exact V|]. intros a A;apply H. intro X;apply A. exact (has_key _ _ X).
 - etransitivity;[apply variant_count|]. rewrite L,key_count. reflexivity.
Qed.
Lemma exposed : cover framed (257^134283264).
Proof.
 destruct (option_size _ (word_size 8)) as (vs&V&L).
 exists (variants None hostKeys vs (fun _=>None)). split.
 - intros m H. apply varying;[exact V|]. intros a A;apply H. intro X;apply A. exact (has_host _ X).
 - etransitivity;[apply variant_count|]. rewrite L,host_count. reflexivity.
Qed.
Definition good sub z : Bits->Prop :=
 both unrestricted (both (fixed sub z) (both unrestricted (both unrestricted (both unrestricted framed)))).
Lemma available sub z : cover (good sub z) room.
Proof.
 exact (combine _ _ _ _ (ordinary _ flag_size) (combine _ _ _ _ (writable sub z)
 (combine _ _ _ _ (ordinary _ bank_size) (combine _ _ _ _ (ordinary _ port_size)
 (combine _ _ _ _ (ordinary _ port_size) exposed))))).
Qed.
Theorem reachable sub z :
 exists l:list (riscv_state*HostMemory), count l = room /\
   forall s h, live z s -> kept sub z s -> framed h -> In (s,h) l.
Proof.
 destruct (available sub z) as (xs&H&C). exists (map (decode z) xs).
 split;[rewrite mapped;exact C|]. intros s h [[E|E] N] M L;apply in_map_iff.
 - exists (true,(riscv_state_MEM8 s,(riscv_state_c_gpr s,
    (riscv_state_c_PC s,(riscv_state_c_Skip s,h))))). split;[cbn [decode];rewrite (rebuild _ _ E N);reflexivity|].
   apply H. repeat split;try exact M;exact L.
 - exists (false,(riscv_state_MEM8 s,(riscv_state_c_gpr s,
    (riscv_state_c_PC s,(riscv_state_c_Skip s,h))))). split;[cbn [decode];rewrite (rebuild _ _ E N);reflexivity|].
   apply H. repeat split;try exact M;exact L.
Qed.
