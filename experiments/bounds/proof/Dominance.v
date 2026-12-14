(** Selected stages charge disjoint parts of the actual execution. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From InitE.Guest Require Import Ast GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Guest CertificateTable.
Open Scope hol_string_scope.
Open Scope N_scope.
From Candidate Require Import Tight ChargedTrace TraceProof TraceRun.
Definition contained (x y:list Entry) := ticks x <= ticks y /\ (ticks x=ticks y -> x=y).
Lemma empty y : contained [] y.
Proof.
 destruct y;split;try reflexivity;[apply N.le_0_l|]. rewrite nilzero,tickone;lia.
Qed.
Lemma idem x : contained x x.
Proof. split;auto;reflexivity. Qed.
Lemma add_event a x y : contained x y -> contained (a::x) (a::y).
Proof. unfold contained. rewrite !tickone;intros [A B]. split;[lia|intro H;rewrite (B ltac:(lia));reflexivity]. Qed.
Lemma together a b x y : contained a b -> contained x y -> contained (a++x) (b++y).
Proof.
 unfold contained. rewrite !append_total. intros [A B] [X Y]. split;[lia|].
 intro H. rewrite (B ltac:(lia)),(Y ltac:(lia));reflexivity.
Qed.
Section Order.
Context {F : Type}.
Theorem increase n : forall m, (n<=m)%nat -> forall st p (s:state 64 F),
 contained (walk n st p s) (walk m st p s).
Proof.
 induction n as [|n IH];intros [|m] H st p s;try lia;try apply empty.
 assert (L : (n<=m)%nat) by lia.
 destruct p;cbn [walk];try unfold invoke.
 all: repeat first
 [solve [apply idem|apply IH;exact L]
 |apply together
 |apply add_event
 |match goal with
  | |- contained (match ?x with _ => _ end) _ => destruct x
  end].
Qed.
End Order.
Theorem same_full s k o e d :
 Minimal s entryName k o e -> ticks (trace s k d)=k ->
 forall n,(d<=n)%nat -> trace s k d=trace s k n.
Proof.
 intros M A n N. destruct (exact_run _ _ _ _ M) as (c&B).
 pose proof (increase d n N [] (Call None entryName []) (set_clock k s)) as [L P].
 pose proof (increase n (c+n)%nat ltac:(lia) [] (Call None entryName []) (set_clock k s)) as [U _].
 fold (trace s k d) (trace s k n) in L,P. fold (trace s k n) (trace s k (c+n)%nat) in U.
 specialize (B (c+n)%nat ltac:(lia)). apply P. lia.
Qed.
