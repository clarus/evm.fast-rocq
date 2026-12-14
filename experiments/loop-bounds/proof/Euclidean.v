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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population InnerTrace Workspace AuxWrite AuxLoop Rotate OuterCore OuterBegin OuterTrace Lexical LexicalScan LexicalPlan HeapExact HeapChain EuclidSites EuclidReach InvCode InvAlloc.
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

Theorem reach : LexicalScan.initial sites.
Proof. exact (LexicalPlan.run _ _ covered InvAlloc.checked). Qed.
Theorem outer : Population.times Allowances.euclidean 13.
Proof.
 rewrite EuclidCode.outer_eq. exact (LexicalScan.attained _ _ _ _ reach cap_outer).
Qed.
Theorem division : Population.times Allowances.division (12*2^256).
Proof.
 rewrite EuclidCode.inner_eq. exact (LexicalScan.attained _ _ _ _ reach cap_inner).
Qed.
Theorem aux : Population.times aux_loop 13.
Proof. exact (LexicalScan.attained _ _ _ _ reach cap_aux). Qed.
Theorem all : Population.lives sites.
Proof.
 constructor;[exact outer|]. constructor;[exact division|]. constructor;[exact aux|constructor].
Qed.
Lemma widen e p i j : Population.times (While e p) i->i<=j->Population.times (While e p) j.
Proof. intros M B s H fuel. exact (N.le_trans _ _ _ (M _ H fuel) B). Qed.
Theorem thresholds : Population.times Allowances.euclidean (2^128) /\
 Population.times Allowances.division (2^272).
Proof.
 split.
 - exact (widen (lit 1) outer_body 13 (2^128) outer ltac:(lia)).
 - exact (widen EuclidCode.test inner_body (12*2^256) (2^272) division ltac:(lia)).
Qed.
