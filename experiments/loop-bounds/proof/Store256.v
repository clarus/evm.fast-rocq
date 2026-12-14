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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple HeapRoom ScratchArena .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall CellVars CellCall StoreBytes StoreOctet .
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
Implicit Types (f:funname) (key:varname) (e:exp 64).
Import SafeCall.
Import WordData PaintWord.
Implicit Types (expr:exp 64).
Import StoreBytes.
Import StoreOctet.

Lemma clean_emit:clean CopySlice.out 32 (routine guestFn_u256_to_be32).
Proof.
 cbn [routine guestFn_u256_to_be32 panLang.body]. apply either;[reflexivity| |].
 - apply start;[discriminate|]. eapply word;[apply at0|lia|].
   do 3 (apply next;[discriminate|];eapply word;[apply at_i|lia|]). apply finished.
 - eapply call;[apply at0|exact writer|lia|].
   do 3 (eapply call;[apply at_i|exact writer|lia|]). apply commit.
Qed.
Theorem effect base width a s v val t:proper s->part base width a 32->
 from s emit [val;V a] (Some (panSem.Return v)) t->delta base width s t.
Proof.
 intros C D (p&l&ret0&A&F&_). unfold lookup_code,emit in A;rewrite code_u256_to_be32 in A.
 cbn [binding guestFn_u256_to_be32] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as V1 U Z;subst p l ret0.
 match type of F with run _ ?g _ _=>exact (clean_emit _ _ _ g _ _ C D eq_refl F) end.
Qed.
Definition masked:=strlit "to_address_masked".
Lemma mask s v vs t a :proper s->ptr (image s) FrameCode.ev a->Buffer.area (plus a 240) 24->
 from s masked vs (Some (panSem.Return v)) t->delta (plus a 240) 24 s t.
Proof.
 intros C B D (p&l&ret0&A&F&_). unfold lookup_code,masked in A;rewrite code_to_address_masked in A.
 cbn [binding guestFn_to_address_masked] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as V1 U Z;subst p l ret0.
 match type of F with run _ ?g _ _=>set (m0:=g) in * end.
 cbn [routine guestFn_to_address_masked panLang.body] in F.
 pose proof (WordData.add m0 (Var Global FrameCode.ev) (lit 240) a (W 240) B eq_refl) as K.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ K F) as (h&G&->).
 match type of G with run ?q ?g _ _=>assert (M:clean (strlit "a") 20 q);
 [eapply call;[apply at0|exact short|lia|];
  do 2 (eapply call;[apply at_i|exact writer|lia|]);apply commit|
  refine (M _ _ (plus a 240) g _ _ C _ (WordData.local _ _ _) G)] end.
 split;[exact D|lia].
Qed.
