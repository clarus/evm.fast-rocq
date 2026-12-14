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
From Galette.HOL.src.list.src Require Import list rich_list.
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
Definition put m a x y c d :=
 (plus a 24 =+ Word d) ((plus a 16 =+ Word c)
  ((plus a 8 =+ Word y) ((a =+ Word x) m))).
Lemma wrote s r t e f a x y c d :
 WordData.gives s e a -> eval s f=Some (assemble x y c d) ->
 run (Store e f) s r t ->
 r=None /\ t=set_memory (put (memory s) a x y c d) s /\ memaddrs s a.
Proof.
 intros A B [E R]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold WordData.gives in A;rewrite A,B in E.
 cbn [assemble V ValWord flatten MAP FLAT APPEND mem_stores] in E.
 unfold mem_store in E.
 destruct (classical_dec _) as [X|];[|reject E].
 repeat match type of E with context[if ?k then _ else _] => destruct k;[|reject E] end.
 injection E as H U;subst. split;[reflexivity|]. split;[|exact X].
 change (set_memory ((plus (plus (plus a 8) 8) 8 =+ Word d)
   ((plus (plus a 8) 8 =+ Word c) ((plus a 8 =+ Word y) ((a =+ Word x) (memory s))))) s=set_memory (put (memory s) a x y c d) s).
 rewrite !append;reflexivity.
Qed.
Lemma store_back m a x y c d : read (put m a x y c d) a=assemble x y c d.
Proof.
 assert (D:forall i j,i<32->j<32->i<>j->plus a i<>plus a j).
 { intros i j I J H E;apply H;exact (distinct a i j ltac:(lia) ltac:(lia) E). }
 assert (Z:forall i,0<i<32->a<>plus a i).
 { intros i A;rewrite <- (zero a) at 1;apply D;lia. }
 assert (U:=Z 8 ltac:(lia)). assert (W:=Z 16 ltac:(lia)). assert (S:=Z 24 ltac:(lia)).
 assert (A:=D 8 16 ltac:(lia) ltac:(lia) ltac:(lia)).
 assert (B:=D 8 24 ltac:(lia) ltac:(lia) ltac:(lia)).
 assert (C:=D 16 24 ltac:(lia) ltac:(lia) ltac:(lia)).
 unfold read,put,UPDATE.
 repeat match goal with |- context[if decide ?p then _ else _] =>
   destruct (decide p);try congruence end;reflexivity.
Qed.
Lemma footprint a m x y c d : area a 32->limited a 32 m (put m a x y c d).
Proof.
 intros A w H.
 assert (Q:within a 32 a) by (unfold within;lia).
 pose proof (inside _ _ 8 A ltac:(lia)).
 pose proof (inside _ _ 16 A ltac:(lia)).
 pose proof (inside _ _ 24 A ltac:(lia)).
 unfold put,UPDATE;repeat destruct (decide _);congruence.
Qed.
Theorem effect s r t e f a v :
 WordData.gives s e a -> eval s f=Some v ->shape_of v=four ->area a 32->
 run (Store e f) s r t ->
 r=None /\ locals t=locals s /\ limited a 32 (memory s) (memory t) /\ read (memory t) a=v.
Proof.
 intros A B S G E. destruct (quad _ S) as (w&x&y&d&->).
 destruct (wrote _ _ _ _ _ _ _ _ _ _ A B E) as [-> [-> _]].
 split;[reflexivity|]. split;[reflexivity|]. split;[apply footprint,G|apply store_back].
Qed.
