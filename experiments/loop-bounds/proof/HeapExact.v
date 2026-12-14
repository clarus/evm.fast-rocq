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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit HeaderReturn ScratchArena HeapRoom.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall Trap Scratch Workspace.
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
Implicit Types (m n:StoreMap).
Import FrameFields Quartet Buffer ByteView WordData.
Implicit Types (i j k len high level low count:N) (big:bool).
Import Degree CellVars.
Import Degree CellVars WordData.
Import CellCall WordData.
Implicit Types (off db:N) (coef:v 64).
Import Workspace.
Implicit Types (buf:Pool).

Definition heap s a := ScratchArena.here s HeapRoom.hp a.
Definition next a len := HeapRoom.rounded a (W len).
Definition addr := strlit "alloc".
Definition result s len v t :=
 exists a,heap s a /\ v=V a /\ heap t (next a len) /\
 globals t=(globals s |+ (HeapRoom.hp,V (next a len))) /\ memory t=memory s.
Lemma body s len v t : proper s->has Body.lim (W len) s->
 run (routine guestFn_alloc) s (Some (panSem.Return v)) t->result s len v t.
Proof.
 intros C H E. destruct (HeapRoom.parameters _ _ _ (proj1 E)) as (w&z&P&_).
 cbn [routine guestFn_alloc body] in E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (P:gives s (Var Global HeapRoom.hp) w) E) as (u&A&->).
 set (g:=set_var HeaderReturn.ptr (V w) s) in *.
 pose proof (Trap.guarded _ _ _ g _ _ C A Logic.I) as B.
 assert (D:has HeaderReturn.ptr w g) by apply WordData.local.
 assert (K:has Body.lim (W len) g) by (apply FrameFields.other;[discriminate|exact H]).
 pose proof (HeapRoom.expression g w (W len) D K) as X.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ X B) as (h&F&->).
 set (g1:=set_var ScratchArena.valueName (V (next w len)) g).
 pose proof (Trap.guarded _ _ _ g1 _ _ C F Logic.I) as G.
 assert (M:gives g1 (ref ScratchArena.valueName) (next w len)) by (apply var,WordData.local).
 destruct (LoopCases.seq _ _ _ _ _ (fun z0 u0 L=>proj1 (Scratch.place g1 _ _ HeapRoom.hp _ _ M L)) G) as (u0&L&R).
 destruct (Scratch.place g1 _ _ HeapRoom.hp _ _ M L) as [_ ->].
 assert (Y:has HeaderReturn.ptr w (set_global HeapRoom.hp (V (next w len)) g1)).
 { change (has HeaderReturn.ptr w g1);apply FrameFields.other;[discriminate|exact D]. }
 destruct (LoopCases.ret _ _ _ _ _ (var _ _ _ Y) R) as [U ->].
 injection U as ->. exists w;split;[exact P|split;[reflexivity|split;[|split;reflexivity]]].
 exact (ScratchArena.here_set g1 HeapRoom.hp (next w len)).
Qed.
Theorem spec s len v t : proper s->from s addr [V (W len)] (Some (panSem.Return v)) t->result s len v t.
Proof.
 intros C (p&l&ret0&L&E&T). unfold lookup_code,addr in L;rewrite PolyCode.code_alloc in L.
 cbn [Witness.binding guestFn_alloc] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (body u len _ _ C eq_refl E) end.
Qed.
Lemma unique s a b : heap s a->heap s b->a=b.
Proof. unfold heap,ScratchArena.here. intros A B;rewrite A in B;injection B;auto. Qed.
Lemma known s a len v t : proper s->heap s a->from s addr [V (W len)] (Some (panSem.Return v)) t->
 v=V a /\ heap t (next a len).
Proof.
 intros C H E. destruct (spec _ _ _ _ C E) as (b&B&->&K&_).
 rewrite (unique _ _ _ H B). auto.
Qed.
Local Transparent ordinaryDomain.
Lemma aligned a : ordinaryDomain a -> w2n a mod 8=0.
Proof.
 unfold ordinaryDomain. intros H. apply pan_globalsProof.in_addresses in H as (i&E&B).
 change (i<3888119741) in B.
 change (a = (n2w 2701131776+n2w i*n2w 8:word 64)%w) in E.
 rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w. change (dimword 64) with (2^64).
 rewrite (N.mod_small _ (2^64)) by lia;lia.
Qed.
Local Opaque ordinaryDomain.
