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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).

Definition first p s := exists q t,live q t /\ q<>p /\ edge q t p s.
Lemma first_live p s : first p s->live p s.
Proof. intros (q&t&L&_&E);exact (Successor.next _ _ _ _ L E). Qed.
Definition initial p (b:N) := match p with
 | While e q=>forall s,first p s->forall fuel,tally fuel e q Population.single s<=b
 | _=>False end.
Lemma rear e p s t : edge (While e p) s (While e p) t ->
 exists z,enabled e s /\ evaluate (p,dec_clock s)=(z,t) /\ onward z=true.
Proof.
 intros A. inversion A;subst.
 all: try solve [eexists;repeat split;eassumption].
 apply (f_equal (@panSem.psize 64)) in H2;cbn [psize] in H2;lia.
Qed.
Theorem all p (b:N) : initial p b->times p b.
Proof.
 destruct p as [| | | | | | | | |e q| | | | | | | | | | |];try exact (fun H=>H).
 intros H s [L _]. remember (While e q) as p eqn:A in L. revert A.
 induction L as [i s k o e0 G P C M|p s x t V IH E];intros A fuel.
 - discriminate A.
 - subst x. destruct (classical_dec (p=While e q)) as [B|B].
   + subst p. destruct (rear _ _ _ _ E) as (z&(w&W&T&Z)&K&R).
     specialize (IH eq_refl (S fuel)). cbn [tally] in IH. rewrite W,T,Z,K,R in IH. lia.
   + refine (H _ _ fuel). exists p,s;split;[exact (accessible _ _ V)|auto].
Qed.
