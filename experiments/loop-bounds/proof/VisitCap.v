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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Stream Ledger Catalogue Counts Weights Four Classes Groups TinyWeights Bands Attach Wrapped MeasuredPhase.
From Candidate Require Import GasBilling FeeTable Reduced RollOption.
From Stdlib Require Import List.
Import ListNotations.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).

Definition turns_up e p n : option N :=
 if n=?0 then Some 0 else
 match plan e p with
 | Some _=>Some (ReachGuard.last*n)
 | _=>None end.

Lemma single e p n (A:Sample) b : turns_up e p n=Some b ->
 (forall s,A p s<=n) -> forall s,total A (While e p) s<=b.
Proof.
 intros H M s. unfold turns_up in H. unfold total.
 generalize (S (N.to_nat (clock s))). revert s.
 destruct (n=?0) eqn:Z.
 - apply N.eqb_eq in Z. subst n. injection H as H. subst b.
   intros s fuel;revert s. induction fuel as [|m IH];intro s;[reflexivity|].
   cbn [tally]. destruct (eval s e) as [[[w]| | ]|];try reflexivity.
   destruct (negb _);[|reflexivity]. destruct (clock s=?0);[reflexivity|].
   destruct (evaluate (p,dec_clock s)) as [z u]. specialize (IH u).
   specialize (M (dec_clock s));destruct (onward z);lia.
 - destruct (plan e p) as [c|] eqn:C;[|discriminate H]. injection H as H;subst b.
   assert (U:forall fuel s,tally fuel e p A s<=credit c p s*n).
   { induction fuel as [|m IH];intro s;[apply N.le_0_l|].
     cbn [tally]. destruct (eval s e) as [[[w]| | ]|] eqn:W;try apply N.le_0_l.
     destruct (negb _) eqn:T;[|apply N.le_0_l]. destruct (clock s=?0) eqn:G;[apply N.le_0_l|].
     destruct (evaluate (p,dec_clock s)) as [z u] eqn:E.
     destruct (certified _ _ _ C s (ex_intro _ w (conj W (conj T G)))) as [J X].
     specialize (IH u). specialize (M (dec_clock s)). destruct (onward z) eqn:O;[|nia].
     specialize (X _ _ E ltac:(destruct z as [[]|];try discriminate O;exact I));nia. }
   intros s fuel. eapply N.le_trans;[apply U|exact (N.mul_le_mono_r _ _ n (credit_cap c p s))].
Qed.

Definition ceiling (A:Sample) p b := forall s,A p s<=b.
Definition key_limit D m := forall f b,m f=Some b->forall p,ceiling (calls D f) p b.
Definition measure D f b := forall (args:list (v 64)) p loc ret,
 lookup_code installed f args=Some (p,(loc,ret))->forall s,proper s->calls D f p s<=b.
Definition watch D m := forall f b,m f=Some b->measure D f b.
Lemma from_limit D m : key_limit D m->watch D m.
Proof. intros M f b H args p loc ret _ s _. exact (M _ _ H p s). Qed.
