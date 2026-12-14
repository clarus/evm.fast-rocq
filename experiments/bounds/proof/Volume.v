From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words.
From InitE.Guest Require Import HostMemory.
From Candidate Require Import FiniteHost FunSize.
Open Scope N_scope.
Definition Mem := word 64 -> word 8.
Definition Bank := word 8 -> word 5 -> word 64.
Definition Ports := word 8 -> word 64.
Definition Bits := (bool * (Mem * (Bank * (Ports * (Ports * HostMemory)))))%type.
Definition volume : N :=
 2 * (256^(2^64) * (((2^64)^32)^256 * ((2^64)^256 * ((2^64)^256 * 257^(2^64))))).
Lemma flag_size : size bool 2.
Proof. exists [true;false];split;[intros [];simpl;auto|reflexivity]. Qed.
Lemma mem_size : size Mem (256^(2^64)).
Proof. exact (fn_size (n2w 0:word 8) _ _ (word_size 64) (word_size 8)). Qed.
Lemma bank_size : size Bank (((2^64)^32)^256).
Proof.
 exact (fn_size (fun _:word 5=>n2w 0:word 64) _ _ (word_size 8)
  (fn_size (n2w 0:word 64) _ _ (word_size 5) (word_size 64))).
Qed.
Lemma port_size : size Ports ((2^64)^256).
Proof. exact (fn_size (n2w 0:word 64) _ _ (word_size 8) (word_size 64)). Qed.
Lemma host_size : size HostMemory (257^(2^64)).
Proof. exact (fn_size (@None (word 8)) _ _ (word_size 64) (option_size _ (word_size 8))). Qed.
Theorem finite_bits : size Bits volume.
Proof.
 exact (pair_size _ _ flag_size (pair_size _ _ mem_size (pair_size _ _ bank_size
 (pair_size _ _ port_size (pair_size _ _ port_size host_size))))).
Qed.
