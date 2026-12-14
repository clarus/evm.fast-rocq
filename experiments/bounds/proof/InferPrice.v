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
From Candidate Require Import DynCost FeeTable.
Definition increase (t:Table) f :=
 match FLOOKUP installed f with
 | Some (_, (p,_)) =>
   match infer t p with
   | None => t
   | Some b => if match t f with Some x => x<=?b | None => false end then t else put t f b
   end
 | None => t end.
Definition advance_table (t:Table) := fold_left increase ordering t.
Local Opaque installed.
Section Price.
Context {F : Type}.
Lemma increase_ok t f : @Sound F installed t -> @Sound F installed (increase t f).
Proof.
 intros S. unfold increase.
 destruct (FLOOKUP installed f) as [[ps [p sh]]|] eqn:E;[|assumption].
 destruct (infer t p) as [b|] eqn:B;[|assumption].
 destruct (match t f with Some x => x<=?b | None => false end);[assumption|].
 intros g n. unfold put. destruct (decide (f=g)) as [Z|];[subst g|apply S].
 intros H args q loc ret L. injection H as H;subst.
 unfold lookup_code in L. rewrite E in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as L J K;subst.
 exact (infer_sound _ S _ _ B).
Qed.
Lemma many fs : forall t, @Sound F installed t ->
 @Sound F installed (fold_left increase fs t).
Proof. induction fs;intros;[assumption|apply IHfs,increase_ok;assumption]. Qed.
Theorem advance_ok t : @Sound F installed t -> @Sound F installed (advance_table t).
Proof. exact (many ordering t). Qed.
End Price.
