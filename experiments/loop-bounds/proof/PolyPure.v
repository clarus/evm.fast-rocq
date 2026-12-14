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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall LocalCheck PolyCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Lemma pure_u256_lt : local_fn (strlit "u256_lt").
Proof.
 apply (prove [] _ _ code_u256_lt).
 - constructor.
 - vm_compute;reflexivity.
Qed.
Lemma pure_u256_add : local_fn (strlit "u256_add").
Proof.
 apply (prove [] _ _ code_u256_add).
 - constructor.
 - vm_compute;reflexivity.
Qed.
Lemma pure_u256_add_carry : local_fn (strlit "u256_add_carry").
Proof.
 apply (prove [] _ _ code_u256_add_carry).
 - constructor.
 - vm_compute;reflexivity.
Qed.
Lemma pure_u256_sub : local_fn (strlit "u256_sub").
Proof.
 apply (prove [] _ _ code_u256_sub).
 - constructor.
 - vm_compute;reflexivity.
Qed.
Lemma pure_u256_is_zero : local_fn (strlit "u256_is_zero").
Proof.
 apply (prove [] _ _ code_u256_is_zero).
 - constructor.
 - vm_compute;reflexivity.
Qed.
Lemma pure_fq_mul : local_fn (strlit "fq_mul").
Proof.
 apply (prove [strlit "u256_lt";strlit "u256_sub"] _ _ code_fq_mul).
 - constructor;[exact pure_u256_lt|]. constructor;[exact pure_u256_sub|]. constructor.
 - vm_compute;reflexivity.
Qed.
Lemma pure_fq_sub : local_fn (strlit "fq_sub").
Proof.
 apply (prove [strlit "u256_lt";strlit "u256_sub";strlit "u256_add"] _ _ code_fq_sub).
 - constructor;[exact pure_u256_lt|]. constructor;[exact pure_u256_sub|]. constructor;[exact pure_u256_add|]. constructor.
 - vm_compute;reflexivity.
Qed.
Lemma pure_mod_half : local_fn (strlit "mod_half").
Proof.
 apply (prove [strlit "u256_add_carry"] _ _ code_mod_half).
 - constructor;[exact pure_u256_add_carry|]. constructor.
 - vm_compute;reflexivity.
Qed.
Lemma pure_mod_sub : local_fn (strlit "mod_sub").
Proof.
 apply (prove [strlit "u256_lt";strlit "u256_sub";strlit "u256_add"] _ _ code_mod_sub).
 - constructor;[exact pure_u256_lt|]. constructor;[exact pure_u256_sub|]. constructor;[exact pure_u256_add|]. constructor.
 - vm_compute;reflexivity.
Qed.
Lemma pure_modinv_bin : local_fn (strlit "modinv_bin").
Proof.
 apply (prove [strlit "u256_is_zero";strlit "u256_lt";strlit "u256_sub";strlit "mod_half";strlit "mod_sub"] _ _ code_modinv_bin).
 - constructor;[exact pure_u256_is_zero|]. constructor;[exact pure_u256_lt|]. constructor;[exact pure_u256_sub|]. constructor;[exact pure_mod_half|]. constructor;[exact pure_mod_sub|]. constructor.
 - vm_compute;reflexivity.
Qed.
Lemma pure_fq_inv : local_fn (strlit "fq_inv").
Proof.
 apply (prove [strlit "modinv_bin";strlit "fq_mul"] _ _ code_fq_inv).
 - constructor;[exact pure_modinv_bin|]. constructor;[exact pure_fq_mul|]. constructor.
 - vm_compute;reflexivity.
Qed.
