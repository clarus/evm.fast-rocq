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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall MarkBack .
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
Import CopySlice FrameFields WordData.
Implicit Types (f:funname) (key:varname) (e:exp 64).
Import SafeCall.
Import MarkBack.
Implicit Types (expr arg:exp 64).

Definition fill e expr arg amount:= FrameCode.issue CopySlice.name [e;expr;arg;amount;ref tmp].
Definition read:=strlit "u256_from_be".
Definition xkey:=strlit "v".
Definition four:=Comb [One;One;One;One].
Definition block e expr arg amount p:= DecCall mark One save []
 (DecCall tmp One HeapExact.addr [lit 32] (Seq (fill e expr arg amount)
 (DecCall xkey four read [ref tmp;amount] (Seq release p)))).
Lemma written s t e expr arg amount a n :proper s->has tmp a s->gives s amount (W n)->size_ok a n->
 run (fill e expr arg amount) s None t->delta a 32 s t /\ locals t=locals s.
Proof.
 intros P A B [C D] E. destruct (FrameCall.regular _ _ _ _ P E) as (vs&u&R&(v&F)&->).
 split;[|reflexivity]. destruct (MarkBack.args _ _ _ _ F) as (x&y&z&w&b&->).
 cbn [OPT_MMAP] in R;unfold gives in B. rewrite B,(var _ _ _ A) in R.
 destruct (eval s e),(eval s expr),(eval s arg);try discriminate R.
 injection R as _ _ _ Y Z;subst w b.
 refine (CopyAvailable.effect a 32 a n s u x z y v P _ F). split;[split;[exact C|lia]|lia].
Qed.
Definition bytes :=strlit "nbytes".
Definition amount_ok s amount :=amount=lit 32 \/
 (amount=ref bytes /\ exists n,has bytes (W n) s /\ n<=32).
Lemma source s amount h u (x y:panSem.v 64):amount_ok s amount->exists n,n<=32 /\
 gives (Meter.later (Meter.later s mark x h) tmp y u) amount (W n).
Proof.
 intros [->|[-> (n&A&B)]].
 - exists 32;split;[lia|reflexivity].
 - exists n;split;[exact B|]. apply var. unfold Meter.later.
   apply FrameFields.other;[discriminate|]. change (has bytes (W n) (Meter.later s mark x h)).
   unfold Meter.later. apply FrameFields.other;[discriminate|exact A].
Qed.
Lemma finished s t e expr arg amount p a r : proper s->Trap.relevant r->
 HeapExact.heap s a->Buffer.area a 32->amount_ok s amount->
 run (block e expr arg amount p) s r t->
 exists u h,proper u /\ globals u=globals s /\ Buffer.limited a 32 (memory s) (memory u) /\
 run p u r h /\ image t=image h.
Proof.
 intros P K H Y D E.
 destruct (exposed _ _ save _ _ _ _ _ (known save eq_refl) P K E) as (vs&v&u&h&R&F&_&J&->).
 injection R as <-. destruct (MarkBack.saved _ _ _ _ H F) as [-> M].
 set (s0:=Meter.later s mark (V a) u) in *.
 pose proof (from_end _ _ _ _ _ P F) as C.
 destruct (exposed _ _ HeapExact.addr _ _ s0 _ _ (known HeapExact.addr eq_refl) C K J) as (vs1&v1&u1&h1&R1&F1&_&J1&->).
 change (Some [V (W 32)]=Some vs1) in R1;injection R1 as <-.
 destruct (HeapExact.spec s0 32 _ _ C F1) as (b&B&->&_&L&N0).
 assert (B0:HeapExact.heap s0 a).
 { change (ptr (image u) HeapRoom.hp a). rewrite M;exact H. }
 pose proof (HeapExact.unique _ _ _ B B0) as ->.
 set (s1:=Meter.later s0 tmp (V a) u1) in *.
 pose proof (from_end _ _ _ _ _ C F1) as C1.
 destruct (prefix CopySlice.name _ _ s1 _ _ (known CopySlice.name eq_refl) C1 K J1) as (u2&A2&J2).
 destruct (source s amount u u1 (V a) (V a) D) as (n&T&V0).
 destruct (written s1 _ _ _ _ _ _ n C1 (WordData.local _ _ _) V0 (conj Y T) A2) as [[G2 [_ W0]] X].
 pose proof (outcome_ok _ s1 _ _ C1 A2) as C2.
 destruct (exposed _ _ read _ _ u2 _ _ (known read eq_refl) C2 K J2) as (vs3&v3&u3&h3&R3&F3&_&J3&->).
 pose proof (silent read _ _ _ _ eq_refl C2 F3) as M3.
 set (s3:=Meter.later u2 xkey v3 u3) in *.
 pose proof (from_end _ _ _ _ _ C2 F3) as C3.
 destruct (prefix drop _ _ s3 _ _ (known drop eq_refl) C3 K J3) as (u4&A4&J4).
 assert (X3:has mark a s3).
 { unfold s3,Meter.later;apply FrameFields.other;[discriminate|].
   change (has mark a u2);unfold has;rewrite X;change (has mark a s1).
   unfold s1,Meter.later;apply FrameFields.other;[discriminate|change (has mark a s0);apply WordData.local]. }
 destruct (released s3 _ _ C3 X3 A4) as [G4 W4].
 unfold image in M,M3;injection M as G0 W1;injection M3 as G3 W3.
 exists u4,h3;split;[exact (outcome_ok _ s3 _ _ C3 A4)|split].
 - change (globals u4=globals s).
   change (globals u4=(globals u3 |+ (HeapRoom.hp,V a))) in G4.
   change (globals u2=globals u1) in G2.
   change (globals u1=(globals u |+ (HeapRoom.hp,V (HeapExact.next a 32)))) in L.
   rewrite G4,<-G3,G2,L,G0. exact (again _ _ _ H).
 - split;[|split;[exact J4|reflexivity]].
   change (memory u4=memory u3) in W4. change (memory u1=memory u) in N0.
   change (Buffer.limited a 32 (memory u1) (memory u2)) in W0.
   rewrite W4,<-W3,<-W1,<-N0;exact W0.
Qed.
