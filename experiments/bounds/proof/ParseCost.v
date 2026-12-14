From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import DynCost InferPrice PhaseTable.
Definition parserTicks := 866996971464483143790.
Theorem parse_bill : infer automatic (routine guestFn_decode_host_input) = Some parserTicks.
Proof. exact (eq_refl (Some parserTicks) <: infer automatic (routine guestFn_decode_host_input) = Some parserTicks). Qed.
Theorem decoder {F} : @Cost F installed (routine guestFn_decode_host_input) parserTicks.
Proof. exact (infer_sound _ automatic_ok _ _ parse_bill). Qed.
