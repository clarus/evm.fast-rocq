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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit Stream Syntax Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population InnerTrace.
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
Import Degree CellVars CellCall Quartet WordData.
Implicit Types (lead linv:v 64).
Import Leading.
Implicit Types (gate:N) (quot:word 64).
Import EuclidCode.
Import EuclidCode Degree Leading.
Import LongDivision.
Import EuclidCode LongDivision.

(** The six allocations remain separate under both rotations. *)
Record Pool := pool { ra:word 64; rb:word 64; sa:word 64; sb:word 64; qc:word 64; work:word 64 }.
Implicit Types (buf:Pool).
Definition rotate buf := pool (rb buf) (ra buf) (sb buf) (work buf) (qc buf) (sa buf).
Definition clear_of a x y := Buffer.separate a x /\ Buffer.separate a y.
Definition auxiliary a x y := full a /\ clear_of a x y.
Definition safe buf :=
 geometry (ra buf) (rb buf) (qc buf) /\
 auxiliary (sa buf) (ra buf) (rb buf) /\
 auxiliary (sb buf) (ra buf) (rb buf) /\
 auxiliary (work buf) (ra buf) (rb buf) /\
 Buffer.separate (sa buf) (sb buf) /\ Buffer.separate (sb buf) (work buf) /\
 Buffer.separate (work buf) (sa buf).
Lemma upright buf : safe buf->safe (rotate buf).
Proof.
 intros [[A [B [C [D [P Q0]]]]] [[U [I J]] [[V0 [K L]] [[W0 [M N0]] [X [Y Z]]]]]].
 unfold safe,rotate,geometry,auxiliary,clear_of;cbn [ra rb sa sb qc work].
 repeat first [assumption|solve [apply Buffer.linked;assumption]|split].
Qed.
Definition pointers buf s :=
 has r0 (ra buf) s /\ has r1 (rb buf) s /\ has quo (qc buf) s /\
 has s0 (sa buf) s /\ has s1 (sb buf) s /\ has tmp (work buf) s.
Definition free key := key<>r0 /\ key<>r1 /\ key<>quo /\ key<>s0 /\ key<>s1 /\ key<>tmp.
Lemma init buf s key v : free key->pointers buf s ->pointers buf (set_var key v s).
Proof.
 intros [D [E [F [G [H J]]]]] [A [B [C [X [Y Z]]]]].
 unfold pointers;repeat split;apply FrameFields.other;congruence.
Qed.
Lemma passed buf s t : locals t=locals s->pointers buf s ->pointers buf t.
Proof. unfold pointers,has;intros L A;rewrite L;exact A. Qed.
Lemma bind buf s t key v : free key->pointers buf s ->pointers buf (Meter.later s key v t).
Proof. intros H X;apply init;[exact H|exact X]. Qed.
Lemma close buf s t key : free key->pointers buf t ->pointers buf (restore key s t).
Proof.
 intros [D [E [F [G [H J]]]]] [A [B [C [X [Y Z]]]]].
 unfold pointers;repeat split;apply FrameFields.save;congruence.
Qed.
Lemma survives buf s t : CellVars.apart [d0] s t ->pointers buf s->pointers buf t.
Proof.
 intros M [A [B [C [X [Y Z]]]]].
 unfold pointers;repeat split;solve [eapply (CellVars.except _ _ _ _ _ M);[cbn;intuition discriminate|eassumption]].
Qed.
Definition remain buf s r t :=
 r=None /\ pointers buf t /\ limited (work buf) 416 (memory s) (memory t).
Lemma next buf s r t u : remain buf s None t->remain buf t r u->remain buf s r u.
Proof.
 intros [_ [_ H]] [R [U V0]];split;[exact R|split;[exact U|exact (Buffer.join _ _ _ _ _ H V0)]].
Qed.
