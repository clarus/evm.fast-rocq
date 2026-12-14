(** The actual Galette RISC-V encoding and the charged width of jumps. *)
From Galette Require Import Base.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.n_bit Require Import words.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmProps.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.cakeml.compiler.encoders.riscv.proofs Require riscv_targetProof.
From InitE.Target Require Import Configuration.
From Candidate Require Import Padding Boot.
Open Scope N_scope.
Lemma exact_width i : wordsOf riscvTarget i = weight i.
Proof.
 change (LENGTH (riscv_target.riscv_enc i)/4 = LENGTH (riscv_target.riscv_ast i)).
 rewrite riscv_targetProof.len_enc_ast,N.mul_comm,N.div_mul by discriminate. reflexivity.
Qed.
Theorem fit_riscv : fit riscvTarget.
Proof.
 unfold fit. replace (wordsOf riscvTarget) with weight; [exact cost_correct|].
 apply functional_extensionality. intro i. symmetry. apply exact_width.
Qed.
Theorem control_prices : prices_ok riscvTarget.
Proof.
 intro i. destruct i as [|w|cmp r arg w|w|r|r w]; [exact I| |destruct arg,cmp| | |];
 rewrite exact_width; unfold weight; cbn [control riscv_target.riscv_ast];
 repeat match goal with |- context[if ?b then _ else _] => destruct b end; cbn [LENGTH]; lia.
Qed.
