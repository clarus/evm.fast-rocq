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
From Candidate Require Import DynCost FeeTable MainCost KeccakInit PhaseTable PrefixCost FixedPass OffsetCall.
Definition refine_entry (t:Table) f :=
 match FLOOKUP installed f with
 | Some (_, (p,_)) =>
   match narrow t p with
   | None => t
   | Some b => if match t f with Some x => x<=?b | None => false end then t else put t f b
   end
 | None => t end.
Definition sweep_table (t:Table) := fold_left refine_entry ordering t.
Local Opaque installed.
Section Price.
Context {F : Type}.
Lemma refine_entry_ok t f : @Sound F installed t -> @Sound F installed (refine_entry t f).
Proof.
 intros S. unfold refine_entry.
 destruct (FLOOKUP installed f) as [[ps [p sh]]|] eqn:E;[|assumption].
 destruct (narrow t p) as [b|] eqn:B;[|assumption].
 destruct (match t f with Some x => x<=?b | None => false end);[assumption|].
 intros g n. unfold put. destruct (decide (f=g)) as [Z|];[subst g|apply S].
 intros H args q loc ret L. injection H as H;subst.
 unfold lookup_code in L. rewrite E in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as L J K;subst.
 exact (narrow_sound _ S _ _ B).
Qed.
Lemma many fs : forall t, @Sound F installed t ->
 @Sound F installed (fold_left refine_entry fs t).
Proof. induction fs;intros;[assumption|apply IHfs,refine_entry_ok;assumption]. Qed.
Theorem sweep_ok t : @Sound F installed t -> @Sound F installed (sweep_table t).
Proof. exact (many ordering t). Qed.
End Price.


Definition fixedTable := sweep_table (put readyTable (strlit "udivmod") 65).
Definition fixedSummary := Eval vm_compute in (List.map fixedTable planNames).
Lemma table_ok : List.map fixedTable planNames=fixedSummary.
Proof. vm_cast_no_check (eq_refl fixedSummary). Qed.
Set Printing Width 100000.
Eval vm_compute in fixedSummary.
Theorem fixed_sound {F} : @Sound F installed fixedTable.
Proof. apply sweep_ok. exact (put_sound _ _ _ _ ready_sound div_code divider). Qed.
