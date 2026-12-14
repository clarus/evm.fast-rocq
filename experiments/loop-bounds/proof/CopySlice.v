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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal .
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

Lemma code_buffer_read : FLOOKUP installed (strlit "buffer_read")=binding guestFn_buffer_read.
Proof. exact (eq_refl (binding guestFn_buffer_read) <: FLOOKUP installed (strlit "buffer_read")=binding guestFn_buffer_read). Qed.
Definition avail:=strlit "avail".
Definition start:=strlit "start".
Definition out:=strlit "out".
Definition size:=strlit "size".
Definition buf:=strlit "buf".
Definition bl:=strlit "buf_len".
Definition copy:=strlit "memcpy".
Definition zero:=strlit "memzero".
Definition name:=strlit "buffer_read".
Lemma inside base width a n s r t : in_bounds base width a n->
 from s zero [V a;V (W n)] r t->PaintEffect.result base width s r t.
Proof.
 intros H (p&l&ret0&L&E&T). unfold lookup_code,zero in L;rewrite code_memzero in L.
 cbn [binding guestFn_memzero] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as P I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (PaintEffect.effect base width false a n u _ _ H eq_refl eq_refl E) end.
Qed.
Definition keep a n i s:=has out a s /\ has size (W n) s /\ has avail (W i) s.
Definition suffix:=FrameCode.issue zero [Op Add [ref out;ref avail];Op Sub [ref size;ref avail]].
Lemma pad base width a n i s t :proper s->in_bounds base width a n->i<=n->keep a n i s->
 run suffix s None t->delta base width s t.
Proof.
 intros C [[Y [U V0]] B] H [A [N0 I]] E.
 destruct (FrameCall.regular _ _ _ _ C E) as (vs&u&R&(v&F)&->).
 pose proof (WordData.add _ _ _ _ _ (var _ _ _ A) (var _ _ _ I)) as G.
 pose proof (sub_n _ _ _ _ _ (var _ _ _ N0) (var _ _ _ I) H ltac:(lia)) as K.
 cbn [OPT_MMAP] in R;unfold gives in G,K;rewrite G,K in R;injection R as <-.
 refine (proj2 (inside base width (plus a i) (n-i) s _ u _ F)).
 split;[split;[exact Y|]|lia]. destruct Y as [D _];rewrite Cyclic.small_add by lia;lia.
Qed.
Definition call:=FrameCode.issue copy [ref out;Op Add [ref buf;ref start];ref avail].
Lemma fill base width a n i s t b x:proper s->in_bounds base width a n->i<=n->keep a n i s->
 has buf b s->has start x s->run call s None t->delta base width s t /\ keep a n i t.
Proof.
 intros C [[Y [U V0]] B] H [A [N0 I]] L X E.
 destruct (FrameCall.regular _ _ _ _ C E) as (vs&u&R&(v&F)&->).
 pose proof (WordData.add _ _ _ _ _ (var _ _ _ L) (var _ _ _ X)) as G.
 cbn [OPT_MMAP] in R;unfold gives in G;rewrite G,(var _ _ _ A),(var _ _ _ I) in R;injection R as <-.
 split;[|split;[exact A|split;[exact N0|exact I]]].
 refine (proj2 (PaintEffect.inside base width a (word_add b x) i s _ u _ F)).
 split;[split;[exact Y|lia]|lia].
Qed.
