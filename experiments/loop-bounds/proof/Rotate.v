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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population InnerTrace Workspace AuxWrite AuxLoop.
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

Ltac read_local :=
 first [assumption|apply WordData.local|apply FrameFields.other;[discriminate|read_local]].
Lemma swap buf s r t : pointers buf s->run swap_code s r t ->
 r=None /\ pointers (rotate buf) t /\ memory t=memory s.
Proof.
 intros [A [B [C [D [H T]]]]] E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (var _ _ _ A) E) as (u&F&->).
 set (g:=set_var saved (V (ra buf)) s) in *.
 assert (Y:has r1 (rb buf) g) by read_local.
 pose proof (LoopCases.sequence _ _ _ _ _ _ _ (var _ _ _ Y) F) as K.
 set (g1:=set_var r0 (V (rb buf)) g) in *.
 assert (Z:has saved (ra buf) g1) by read_local.
 pose proof (LoopCases.sequence _ _ _ _ _ _ _ (var _ _ _ Z) K) as L.
 set (g2:=set_var r1 (V (ra buf)) g1) in *.
 assert (X:has s0 (sa buf) g2) by read_local.
 pose proof (LoopCases.sequence _ _ _ _ _ _ _ (var _ _ _ X) L) as J.
 set (g3:=set_var saved (V (sa buf)) g2) in *.
 assert (M:has s1 (sb buf) g3) by read_local.
 pose proof (LoopCases.sequence _ _ _ _ _ _ _ (var _ _ _ M) J) as N0.
 set (g4:=set_var s0 (V (sb buf)) g3) in *.
 assert (P:has tmp (work buf) g4) by read_local.
 pose proof (LoopCases.sequence _ _ _ _ _ _ _ (var _ _ _ P) N0) as R.
 set (g5:=set_var s1 (V (work buf)) g4) in *.
 assert (S:has saved (sa buf) g5) by read_local.
 destruct (LoopCases.set _ _ _ _ _ _ (var _ _ _ S) R) as [-> ->].
 split;[reflexivity|split;[|reflexivity]].
 apply Workspace.close;[unfold free;repeat split;discriminate|].
 unfold pointers,rotate;cbn [ra rb sa sb qc work]. repeat split;read_local.
Qed.
Lemma aux_swap buf s r t : safe buf->pointers buf s->proper s->
 run (Dec jx One (lit 0) (Seq aux_loop swap_code)) s r t->
 r=None /\ pointers (rotate buf) t /\ limited (work buf) 416 (memory s) (memory t).
Proof.
 intros A X C E. destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) E) as (h&G&->).
 set (g:=set_var jx (V (W 0)) s) in *.
 assert (T:pointers buf g) by (apply Workspace.init;[unfold free;repeat split;discriminate|exact X]).
 assert (I:has jx (W 0) g) by apply WordData.local.
 destruct (LoopCases.seq _ _ _ _ _ (fun z u D=>proj1 (AuxLoop.walk buf 0 g _ _ A ltac:(lia) T I C D)) G)
 as (u&B&D).
 destruct (AuxLoop.walk buf 0 g _ _ A ltac:(lia) T I C B) as [_ [L M]].
 destruct (swap _ _ _ _ L D) as [-> [R H]].
 split;[reflexivity|split;[apply Workspace.close;[unfold free;repeat split;discriminate|exact R]|]].
 change (limited (work buf) 416 (memory s) (memory h));rewrite H;exact M.
Qed.
Theorem finished buf s r t : safe buf->pointers buf s->proper s->run finish s r t->
 r=None /\ pointers (rotate buf) t /\ limited (work buf) 416 (memory s) (memory t).
Proof.
 intros A X C E. destruct (LoopCases.seq _ _ _ _ _ (fun z u D=>proj1 (AuxLoop.copy _ _ _ _ A X C D)) E)
 as (u&B&D). destruct (AuxLoop.copy _ _ _ _ A X C B) as [_ [L M]].
 destruct (aux_swap _ _ _ _ A L (outcome_ok _ _ _ _ C B) D) as [-> [Y R]].
 split;[reflexivity|split;[exact Y|exact (Buffer.join _ _ _ _ _ M R)]].
Qed.
