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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances.
Implicit Types (r z:option (result 64)).
Implicit Types (A:Sample) (e:exp 64).

Definition single : Sample := fun _ _=>1.
Definition spent A p b := forall s,live p s -> A p s<=b.
Definition times p b := match p with
 | While e q=>forall s,live p s->forall fuel,tally fuel e q single s<=b
 | _=>False end.
Definition lives (xs:list instance) :=
 List.Forall (fun i=>times (fst i) (snd i)) xs.
Lemma quota xs p n : lives xs -> cap xs p=Some n->times p n.
Proof.
 intros A. induction A as [|[q b] l B M IH];[discriminate|].
 cbn [cap]. destruct (programs q p) as [->|];[intro H;injection H as H;subst n;exact B|apply IH].
Qed.
Theorem proportional A e p b : spent A p b ->
 forall fuel s, live (While e p) s -> tally fuel e p A s<=tally fuel e p single s*b.
Proof.
 intros H. induction fuel as [|m IH];intros s L;[reflexivity|].
 cbn [tally]. destruct (eval s e) as [[[w]| | ]|] eqn:W;try apply N.le_0_l.
 destruct (negb _) eqn:T;[|apply N.le_0_l]. destruct (clock s=?0) eqn:G;[apply N.le_0_l|].
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:E.
 assert (U:enabled e s) by (exists w;auto).
 specialize (H (dec_clock s) (Successor.next _ _ _ _ L (Seen.body _ _ _ U))).
 unfold single in IH |- *. destruct (onward z) eqn:O;[|nia].
 specialize (IH u (Successor.next _ _ _ _ L (Seen.again _ _ _ _ _ U E O))). nia.
Qed.
Lemma priced A e p a b : times (While e p) a -> spent A p b ->
 spent (total A) (While e p) (a*b).
Proof.
 intros H B s L. eapply N.le_trans;[exact (proportional _ _ _ _ B (S (N.to_nat (clock s))) s L)|].
 apply N.mul_le_mono_r,H,L.
Qed.
Lemma free A e p : spent A p 0 -> spent (total A) (While e p) 0.
Proof.
 intros B s L. pose proof (proportional _ _ _ _ B (S (N.to_nat (clock s))) s L) as J.
 now rewrite N.mul_0_r in J.
Qed.
Definition drops e p (R:VM->N) :=
 forall s,live (While e p) s -> enabled e s ->
 0<R s /\ forall r u,evaluate (p,dec_clock s)=(r,u) -> onward r=true -> R u<R s.
Lemma decreasing e p R : drops e p R ->
 forall fuel s,live (While e p) s->tally fuel e p single s<=R s.
Proof.
 intros H. induction fuel as [|m IH];intros s L;[apply N.le_0_l|].
 cbn [tally]. destruct (eval s e) as [[[w]| | ]|] eqn:W;try apply N.le_0_l.
 destruct (negb _) eqn:T;[|apply N.le_0_l]. destruct (clock s=?0) eqn:G;[apply N.le_0_l|].
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:E.
 assert (U:enabled e s) by (exists w;auto).
 destruct (H s L U) as [P X]. unfold single in IH |- *.
 destruct (onward z) eqn:O;[|lia]. specialize (X z u E O).
 specialize (IH u (Successor.next _ _ _ _ L (Seen.again _ _ _ _ _ U E O))). lia.
Qed.
Lemma ranked e p R n : rank e p R n->times (While e p) n.
Proof.
 intros [M D] s L fuel. eapply N.le_trans;[|exact (M _ (ok _ _ L))].
 refine (decreasing _ _ _ _ _ _ L). intros u P E. destruct (D _ (ok _ _ P) E) as [W F].
 split;[exact W|]. intros z t K Q. apply (F _ _ K). destruct z as [[]|];try discriminate Q;exact I.
Qed.
