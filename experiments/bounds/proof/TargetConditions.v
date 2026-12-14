From Galette Require Import Base Classical.
From Stdlib Require Import Setoid.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.relation Require Import relation.
From Galette.HOL.src.finite_maps Require Import alist sptree.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics.proofs Require Import evaluateProps.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require Import labLang lab_to_target.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem backendProps.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem targetProps.
From Galette.cakeml.compiler.backend.semantics Require Import labSem labProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require Import
  basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove
  code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share.
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
  mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.
From InitE.Target Require Import ReducedTypes Configuration ReducedEncoderCases.
From InitE.InitE Require Import SubmissionModel.
From Candidate Require Import Padding LabProof Width.
Open Scope N_scope.

(** Suffices to check a local syntactic property for each compiled line.
    Lengths are those carried by the encoded lab program, including padding. *)
From InitE.Compilation Require Import CompilerConfig.
From Galette.cakeml.compiler.backend Require Import lab_filter.
From Galette.cakeml.compiler.backend Require stack_to_lab.
From InitE.Baseline Require Import Metadata.
From Candidate Require Import StackNames FilterReady LabSize.
Definition nativeSections := MAP stack_to_lab.prog_to_section renamed.
Definition translated := filter_skip nativeSections.
Fixpoint locate (xs:list (line 64)) (i:N) :=
 match xs with
 | [] => i
 | Label _ _ _::ys => locate ys i
 | Asm (ShareMem _ _ _) _ _ :: _ => i
 | _::ys => locate ys (i+1)
 end.
Definition at_mmio := Eval vm_compute in locate (List.concat (MAP Section_lines translated)) 0.
Eval vm_compute in at_mmio.
Definition check_at i (xs:list (sec 64)) : bool :=
 match asm_fetch_aux i xs with
 | Some (Asm (ShareMem _ _ _) _ _) => true | _ => false end.
Lemma witness_checked : check_at at_mmio translated = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma has_share i xs : check_at i xs = true -> ~ no_share_mem_inst xs.
Proof.
 unfold check_at. intros A H.
 destruct (asm_fetch_aux i xs) as [[|m ls k|]|] eqn:E;try discriminate.
 destruct m as [| |op r d];try discriminate. exact (H i op r d ls k E).
Qed.
Lemma has_mmio : ~ no_share_mem_inst translated.
Proof. exact (has_share _ _ witness_checked). Qed.
Lemma no_install_checked : layoutCheck translated = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma names : find_ffi_names translated = TAKE 2 baselineNames.
Proof. vm_cast_no_check (eq_refl (TAKE 2 baselineNames)). Qed.
Lemma basics : precheck translated = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem valid : basic.good_code ac (@LN (spt N)) translated.
Proof. exact (static_good _ basics). Qed.
