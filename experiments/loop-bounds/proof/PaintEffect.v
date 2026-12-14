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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Quartet Buffer FrameCode FrameFields StoreFour PolyCode PaintCode PaintWord PaintLoop.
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
Import PaintLoop.
Definition result a n s r t := r=Some (panSem.Return (V (W 0))) /\ delta a n s t.
Section Region.
Variable base :word 64.
Variable width:N.
Lemma effect copy a n s r t : in_bounds base width a n->has dst a s->has lim (W n) s->
 run (PaintCode.body copy) s r t->result base width s r t.
Proof.
 intros A D Y E. destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) E) as (u&F&->).
 set (m:=set_var ix (V (W 0)) s) in *.
 assert (I:limit a n m).
 { exists 0;split;[lia|unfold m,keep];split;[apply FrameFields.other;[discriminate|exact D]|].
   split;[apply FrameFields.other;[discriminate|exact Y]|apply WordData.local]. }
 destruct (LoopCases.seq _ _ _ _ _ (fun z v T=>proj1 (pair base width copy a n A m z v I T)) F) as (v&T&U).
 destruct (pair base width copy a n A m _ _ I T) as [_ [P B]].
 assert (L:forall p q,stage base width a n p->stage base width a n q->forall g z h,
     limit a n g->run (Seq p (Seq q (panLang.Return (lit 0)))) g z h->result base width g z h).
 { intros p q M N0 g z h C K.
   destruct (LoopCases.seq _ _ _ _ _ (fun l h0 R=>proj1 (M g l h0 C R)) K) as (j&G&H).
   destruct (M g _ _ C G) as [_ [W X]].
   destruct (LoopCases.seq _ _ _ _ _ (fun l h0 R=>proj1 (N0 j l h0 X R)) H) as (i&J&R).
   destruct (N0 j _ _ X J) as [_ [S Z]].
   destruct (LoopCases.ret _ _ _ _ _ (lit_ok i 0) R) as [-> ->].
   split;[reflexivity|exact (PaintCode.join _ _ _ _ _ W S)]. }
 destruct (L (pass copy false [0;1;2;3;4;5;6;7] 8) (pass copy false [0] 1) ltac:(intros g z m0 B0 D0;eapply many;[exact A|exact B0| | |exact D0];[lia|repeat constructor]) ltac:(intros g z m1 B1 D1;eapply many;[exact A|exact B1| | |exact D1];[lia|repeat constructor]) v _ _ B U) as [V0 J].
 - split;[exact V0|exact (PaintCode.join _ _ _ _ _ P J)].
Qed.
Theorem inside a b n s r t : in_bounds base width a n->
 from s (strlit "memcpy") [V a;V b;V (W n)] r t->result base width s r t.
Proof.
 intros H (p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_memcpy in L.
 cbn [binding guestFn_memcpy] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as P I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (effect true a n u _ _ H eq_refl eq_refl E) end.
Qed.
End Region.
Theorem copy a b n s r t : set_up a n->
 from s (strlit "memcpy") [V a;V b;V (W n)] r t->result a n s r t.
Proof. intros A;apply inside,whole,A. Qed.
Theorem zero a n s r t : set_up a n->
 from s (strlit "memzero") [V a;V (W n)] r t->result a n s r t.
Proof.
 intros H (p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_memzero in L.
 cbn [binding guestFn_memzero] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as P I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (effect a n false a n u _ _ (whole _ _ H) eq_refl eq_refl E) end.
Qed.
