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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).

Import asm panLang WordData FrameFields FrameCall PaintCode PaintLoop.
Implicit Types (base:word 64) (width len i j k n:N).
Import CopySlice.

Definition setup a n b x s:=has out a s /\ has size (W n) s /\ has buf b s /\ has start x s.
Lemma stays a n b x i s :setup a n b x s->setup a n b x (set_var avail (V (W i)) s).
Proof.
 intros (A&N0&B&X). repeat split;apply FrameFields.other;[discriminate|assumption|discriminate|assumption|discriminate|assumption|discriminate|assumption].
Qed.
Definition clip := If (Cmp Lower (ref size) (ref avail)) (Assign Local avail (ref size)) Skip.
Lemma available base width a n i s t b x:proper s->in_bounds base width a n->i<2^64->
 setup a n b x s->has avail (W i) s->run (Seq clip CopySlice.call) s None t->
 exists j,j<=n /\ delta base width s t /\ keep a n j t.
Proof.
 intros C D H M I E. pose proof (proj2 D) as L.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (h&G&J).
 pose proof (proj1 (proj2 M)) as N0.
 pose proof (Unpack.choice _ _ _ _ _ _ _ (WordData.lower _ _ _ _ _ (var _ _ _ N0) (var _ _ _ I) ltac:(lia) H) G) as K.
 destruct (n<?i) eqn:B.
 - destruct (LoopCases.set _ _ _ _ _ _ (var _ _ _ N0) K) as [_ ->].
   set (s0:=set_var avail (V (W n)) s) in *.
   destruct (stays _ _ _ _ n _ M) as (A&N1&B1&X).
   exists n;split;[lia|]. exact (fill _ _ _ n n s0 _ _ _ C D ltac:(lia) (conj A (conj N1 (WordData.local _ _ _))) B1 X J).
 - apply N.ltb_ge in B. destruct (LoopCases.skip _ _ _ K) as [_ ->].
   destruct M as (A&N1&B1&X). exists i;split;[exact B|].
   exact (fill _ _ _ _ _ _ _ _ _ C D B (conj A (conj N1 I)) B1 X J).
Qed.
Definition first:=If (Cmp Lower (ref start) (ref bl))
 (Seq (Assign Local avail (Op Sub [ref bl;ref start])) (Seq clip CopySlice.call)) Skip.
Lemma prepare base width a n s t b x y:proper s->in_bounds base width a n->
 setup a n b x s->has avail (W 0) s->has bl y s->run first s None t->
 exists j,j<=n /\ delta base width s t /\ keep a n j t.
Proof.
 intros C D M I Y E. pose proof (proj2 (proj2 (proj2 M))) as X.
 pose proof (WordData.compare s Lower _ _ _ _ (var _ _ _ X) (var _ _ _ Y)) as U.
 cbn [word_cmp] in U;rewrite word_lo_w2n in U.
 pose proof (Unpack.choice _ _ _ _ _ _ _ U E) as K.
 destruct (w2n x<?w2n y) eqn:B.
 - apply N.ltb_lt in B.
   pose proof (sub_n _ _ _ _ _ (as_n _ _ _ (var _ _ _ Y)) (as_n _ _ _ (var _ _ _ X)) ltac:(lia) (word_span y)) as Z.
   pose proof (LoopCases.sequence _ _ _ _ _ _ _ Z K) as J.
   exact (available _ _ _ _ (w2n y-w2n x) (set_var avail (V (W (w2n y-w2n x))) s) _ _ _ C D
     ltac:(pose proof (word_span y);lia) (stays _ _ _ _ _ _ M) (WordData.local _ _ _) J).
 - destruct (LoopCases.skip _ _ _ K) as [_ ->].
   exists 0;split;[lia|split;[apply PaintCode.nil|]].
   destruct M as (A&N0&_);repeat split;assumption.
Qed.

Lemma copied base width a n s t b x y v:proper s->in_bounds base width a n->
 has bl y s->setup a n b x s->
 run (routine guestFn_buffer_read) s (Some (panSem.Return v)) t->delta base width s t.
Proof.
 intros C D Y M E. cbn [routine guestFn_buffer_read panLang.body] in E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) E) as (h&G&->).
 set (s0:=set_var avail (V (W 0)) s) in *.
 destruct (LowerWrite.after _ _ _ _ _ G eq_refl Logic.I) as (u&A&B).
 destruct (prepare _ _ _ _ s0 _ _ _ y C D (stays _ _ _ _ _ _ M) (WordData.local _ _ _) (FrameFields.other _ avail bl _ _ ltac:(discriminate) Y) A) as (j&H&P&K).
 destruct (LowerWrite.after _ _ _ _ _ B eq_refl Logic.I) as (u1&F&J).
 destruct (Unpack.leave _ _ _ _ J) as (_&_&_&->).
 exact (PaintCode.join _ _ _ _ _ P (pad _ _ _ _ _ _ _ (outcome_ok _ s0 _ _ C A) D H K F)).
Qed.
Theorem effect base width a n s t b x y v:proper s->in_bounds base width a n->
 from s CopySlice.name [V b; V y; V x; V (W n); V a] (Some (panSem.Return v)) t->delta base width s t.
Proof.
 intros C D (p&l&ret0&L&E&T). unfold lookup_code,CopySlice.name in L;rewrite code_buffer_read in L.
 cbn [binding guestFn_buffer_read] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as P I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (copied base width a n u t b x y v C D eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))) E) end.
Qed.
