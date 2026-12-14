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
From Candidate Require Import DynCost FeeTable MainCost KeccakInit PhaseTable.
Definition improve (t:Table) f :=
 match FLOOKUP installed f with
 | Some (_, (p,_)) =>
   match predict t p with
   | None => t
   | Some b => if match t f with Some x => x<=?b | None => false end then t else put t f b
   end
 | None => t end.
Definition widen_table (t:Table) := fold_left improve ordering t.
Local Opaque installed.
Section Price.
Context {F : Type}.
Lemma improve_ok t f : @Sound F installed t -> @Sound F installed (improve t f).
Proof.
 intros S. unfold improve.
 destruct (FLOOKUP installed f) as [[ps [p sh]]|] eqn:E;[|assumption].
 destruct (predict t p) as [b|] eqn:B;[|assumption].
 destruct (match t f with Some x => x<=?b | None => false end);[assumption|].
 intros g n. unfold put. destruct (decide (f=g)) as [Z|];[subst g|apply S].
 intros H args q loc ret L. injection H as H;subst.
 unfold lookup_code in L. rewrite E in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as L J K;subst.
 exact (predict_sound _ S _ _ B).
Qed.
Lemma many fs : forall t, @Sound F installed t ->
 @Sound F installed (fold_left improve fs t).
Proof. induction fs;intros;[assumption|apply IHfs,improve_ok;assumption]. Qed.
Theorem widen_ok t : @Sound F installed t -> @Sound F installed (widen_table t).
Proof. exact (many ordering t). Qed.
End Price.

Definition readyTable := widen_table
 (put (put automatic (strlit "keccak_f1600") 24) (strlit "keccak_absorb_block") 42).
Definition summary := Eval vm_compute in (List.map readyTable planNames).
Lemma table_ok : List.map readyTable planNames=summary.
Proof. vm_cast_no_check (eq_refl summary). Qed.
Set Printing Width 100000.
Eval vm_compute in summary.
Theorem ready_sound {F} : @Sound F installed readyTable.
Proof.
 apply widen_ok. refine (put_sound _ _ _ _ _ absorb_code absorb).
 exact (put_sound _ _ _ _ automatic_ok f_code permutation).
Qed.
