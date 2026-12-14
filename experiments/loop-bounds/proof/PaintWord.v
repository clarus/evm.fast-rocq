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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Triple.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Quartet Buffer FrameCode FrameFields StoreFour PolyCode PaintCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData FrameFields Buffer.
Implicit Types (x y c d:word 64) (i j k n:N) (copy wide:bool).
Import PaintCode.

Lemma written a n s x y : within a n x ->delta a n s (RecordIO.written s x y).
Proof.
 intros M. split;[reflexivity|split;[reflexivity|intros w D]].
 cbn [RecordIO.written set_memory memory]. unfold UPDATE.
 destruct (decide _);[subst;contradiction|reflexivity].
Qed.
Lemma store a n s x y e f r t : within a n x->gives s e x->gives s f y->
 run (Store e f) s r t ->r=None /\ delta a n s t /\ locals t=locals s.
Proof.
 intros M A B [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold gives,V in A,B;rewrite A,B in E.
 cbn [ValWord flatten mem_stores] in E. unfold mem_store in E.
 destruct (classical_dec _);[|reject E]. injection E as U T. subst r t.
 split;[reflexivity|split;[apply (written a n s x y M)|reflexivity]].
Qed.
Lemma narrow a n x : area a n->within a n x -> within a n (byte_align x).
Proof.
 intros [M K] H. unfold within in *. unfold byte_align;rewrite w2n_align.
 change (w2n a<= w2n x / 8 * 8 <w2n a+n). lia.
Qed.
Lemma byte a n s x e f r t : area a n->within a n x->gives s e x->
 run (StoreByte e f) s r t->r=None /\ delta a n s t /\ locals t=locals s.
Proof.
 intros A M G [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold gives,V in G;rewrite G in E.
 destruct (eval s f) as [[[y]| | ]|];try reject E.
 cbn [ValWord] in E. unfold mem_store_byte in E. destruct (memory s (byte_align x)), (classical_dec _);[|reject E].
 injection E as U T;subst r t. split;[reflexivity|split;[|reflexivity]].
 apply (written _ _ _ _ _ (narrow _ _ _ A M)).
Qed.
Definition part b k a n :=area b k /\ w2n b<=w2n a /\ w2n a+n<=w2n b+k.
Lemma subrange b k a n i : part b k a n->i<n->within b k (plus a i).
Proof.
 intros [[M _] [B H]] K. unfold within. rewrite Cyclic.small_add by lia. lia.
Qed.
Section Region.
Variable base :word 64.
Variable width:N.
Lemma one copy wide j s r t a n i : part base width a n->keep a n i s->i+j<n->
 run (poke copy wide j) s r t->r=None /\ delta base width s t /\ keep a n i t.
Proof.
 intros A I B E. pose proof (PaintCode.ptr _ _ _ _ j I) as G.
 pose proof (subrange _ _ _ _ _ A B) as L.
 assert (D:r=None /\ delta base width s t /\ locals t=locals s).
 { destruct wide;[|exact (byte _ _ _ _ _ _ _ _ (proj1 A) L G E)].
   destruct copy;[|exact (store _ _ _ _ _ _ _ _ _ L G (lit_ok s 0) E)].
   pose proof E as [K R]. unfold poke in K. rewrite evaluate_unfold in K;cbn [evaluate_body] in K.
   pose proof G as H. unfold gives,V in H;rewrite H in K.
   destruct (eval s (panLang.Load One (at_of src j))) as [v|] eqn:U;[|reject K].
   destruct (Access.load _ _ _ U) as (w&_&_&->).
   destruct (memory s w) as [y] eqn:Z.
   exact (store _ _ _ _ _ _ _ _ _ L G U E). }
 destruct D as [R [Y K]];split;[exact R|split;[exact Y|exact (follows _ _ _ _ _ I K)]].
Qed.
Lemma sweep copy wide ks k s a n i r t : part base width a n->keep a n i s->
 i+k<=n->List.Forall (fun j=>j<k) ks->run (step copy wide ks k) s r t->
 r=None /\ delta base width s t /\ keep a n (i+k) t.
Proof.
 intros A I B T E. revert s I E. induction T as [|j ks H K IH];intros s I E.
 - destruct I as [D [L X]].
   destruct (LoopCases.set _ _ _ _ _ _ (add_n _ _ _ _ _ (var _ _ _ X) (lit_ok s k)) E) as [-> ->].
   split;[reflexivity|split;[exact (PaintCode.nil base width s)|]].
   split;[apply FrameFields.other;[discriminate|exact D]|].
   split;[apply FrameFields.other;[discriminate|exact L]|apply WordData.local].
 - destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)].
   + contradiction (W (proj1 (one copy wide j _ _ _ _ _ _ A I ltac:(lia) Y))).
   + destruct (one copy wide j _ _ _ _ _ _ A I ltac:(lia) Y) as [_ [P Q]].
     destruct (IH u Q F) as [U [V0 J]]. split;[exact U|split;[exact (PaintCode.join _ _ _ _ _ P V0)|exact J]].
Qed.

End Region.
