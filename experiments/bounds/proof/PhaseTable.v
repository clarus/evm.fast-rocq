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
From Candidate Require Import DynCost InferPrice FeeTable.
Definition seeds := put (put (fun _ => None)
 (strlit "input_blob") 134217729) (strlit "output_write") last.
Definition automatic := advance_table seeds.
Definition prices := Eval vm_compute in (List.map automatic planNames).
Lemma exported_prices : List.map automatic planNames=prices.
Proof. vm_cast_no_check (eq_refl prices). Qed.
Set Printing Width 100000.
Eval vm_compute in prices.
Definition parsing := Eval vm_compute in (infer automatic (routine guestFn_decode_host_input)).
Eval vm_compute in parsing.
Local Opaque installed.
Theorem write_cap {F} : @Cost F installed (routine guestFn_output_write) last.
Proof.
 intros s C. apply (write_linear _ _ C). unfold number.
 destruct (FLOOKUP _ _) as [[[w]| | ]|];[exact (span false w)| | |];unfold last;lia.
Qed.
Theorem automatic_ok {F} : @Sound F installed automatic.
Proof.
 apply advance_ok. unfold seeds.
 refine (put_sound _ _ _ guestFn_output_write _ output_installed write_cap).
 refine (put_sound _ _ _ guestFn_input_blob _ input_installed acquisition).
 intros f n H;discriminate H.
Qed.
