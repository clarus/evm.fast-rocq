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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple HeapRoom ScratchArena HeaderReturn LastDigit NormalBits ShiftMask DivideCode .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:words.word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:words.word 64).

Import asm panLang WordData FrameFields FrameCall PaintCode PaintLoop.
Implicit Types (base:words.word 64) (width len i j k n:N).
Import CopySlice.
Import CopySlice FrameFields WordData.
Implicit Types (fn:funname) (key:varname) (e:exp 64).
Import SafeCall.
Import FrameCode FrameStore FrameFields FrameChain FrameCall WordData.
Implicit Types (m:World) (f:Pair) (fs:list Pair) (roof:words.word 64).
Import FrameSpace FrameChain FrameFields FrameStore.
Implicit Types (Q:World->list Pair->Prop).
Import MemoryLayout.
Implicit Types (amount expr arg:exp 64).
Import FrameStore FrameFields WordData.
Implicit Types (val resultv:panSem.v 64).
Import SatWord.

Definition ceil:=strlit "ceil32".
Definition words:=strlit "words_of".
Definition mask w:=word_and w (W 31).
Definition inc w:=word_sub (W 32) (mask w).
Definition round w:=if w2n w mod 32=?0 then w else Saturating.clamp w (inc w).
Lemma masked w:w2n (mask w)=w2n w mod 32.
Proof. unfold mask;rewrite NormalBits.and_number. change (w2n (W 31)) with (N.ones 5);apply N.land_ones. Qed.
Lemma span w : w2n w<=w2n (round w) /\
 (w2n (round w) mod 32=0 \/ w2n (round w)=ReachGuard.last).
Proof.
 unfold round. destruct (w2n w mod 32=?0) eqn:B;[apply N.eqb_eq in B;split;[lia|left;exact B]|].
 rewrite Saturating.top. unfold inc. rewrite word_sub_w2n.
 - rewrite masked. change (w2n (W 32)) with 32. pose proof (SatWord.numeric w). unfold ReachGuard.last in *;lia.
 - rewrite word_ls_w2n;apply N.leb_le;rewrite masked;change (w2n (W 32)) with 32;lia.
Qed.
Lemma aligned w :w2n w mod 32=0->round w=w.
Proof. intros H;unfold round;rewrite H;reflexivity. Qed.
Lemma rounded s w v t:proper s->from s ceil [V w] (Some (panSem.Return v)) t->v=V (round w).
Proof.
 intros P (p&l&ret0&A&F&_). unfold lookup_code,ceil in A;rewrite code_ceil32 in A.
 cbn [binding guestFn_ceil32] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as V1 U Z;subst p l ret0.
 match type of F with run _ ?g _ _=>set (m0:=g) in * end.
 cbn [routine guestFn_ceil32 panLang.body] in F.
 pose proof (ShiftMask.and_e m0 (ref (strlit "v")) (lit 31) w (W 31) eq_refl eq_refl) as M.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ M F) as (h&G&->).
 set (g:=set_var (strlit "r") (V (mask w)) m0) in *.
 assert (R:has (strlit "r") (mask w) g) by apply WordData.local.
 pose proof (WordData.eq_n g _ _ _ _ (as_n _ _ _ (var _ _ _ R)) (lit_ok g 0) (word_span _) ltac:(lia)) as K.
 rewrite masked in K;unfold round.
 destruct (Unpack.separate _ _ _ _ _ G) as [[W0 E]|(u&E&J)];
 pose proof (Unpack.choice _ _ _ _ _ _ _ K E) as Y;destruct (w2n w mod 32=?0).
 - destruct (LoopCases.ret (ref (strlit "v")) g _ _ (V w) eq_refl Y) as [T _]. injection T;auto.
 - contradiction (W0 (proj1 (LoopCases.skip _ _ _ Y))).
 - destruct (Unpack.leave _ _ _ _ Y) as (z&_&T&_);discriminate T.
 - destruct (LoopCases.skip _ _ _ Y) as [_ ->].
   destruct (Reservoir.pure _ _ _ (ref (strlit "v")) _ _ g w (inc w) _ _ Saturating.added P eq_refl
     (WordData.sub _ _ _ _ _ (lit_ok g 32) (var _ _ _ R)) J) as (u1&h1&_&_&B&_&J1&_).
   destruct (LoopCases.ret _ _ _ _ _ (var _ _ _ B) J1) as [T _]. injection T;auto.
Qed.
Lemma count s val v t:proper s->from s words [val] (Some (panSem.Return v)) t->
 exists w,v=V w /\ w2n w<2^59.
Proof.
 intros P (p&l&ret0&A&F&_). unfold lookup_code,words in A;rewrite code_words_of in A.
 cbn [binding guestFn_words_of] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as V1 U Z;subst p l ret0.
 match type of F with run _ ?g _ _=>set (m0:=g) in * end.
 cbn [routine guestFn_words_of panLang.body] in F.
 destruct (Terminal.returned _ _ _ _ _ m0 _ _ P F) as (vs&y&u&h&_&_&B&J&->).
 destruct (SatWord.shape _ B) as (z&->).
 match type of J with run _ ?g _ _=>set (m1:=g) in * end.
 destruct (Unpack.leave _ _ _ _ J) as (x&D&T&_). injection T as <-.
 change (Some (V (word_lsr z 5))=Some v) in D;injection D as <-.
 exists (word_lsr z 5);split;[reflexivity|]. rewrite BitCount.numeric. pose proof (word_span z). lia.
Qed.
