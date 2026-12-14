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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision.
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

Lemma one : CellCall.declared DegreeScan.scan One.
Proof.
 intros vs p l ret0 L. unfold lookup_code,DegreeScan.scan in L;rewrite code_fq_poly_deg in L.
 cbn [Witness.binding guestFn_fq_poly_deg] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U I R;subst;reflexivity.
Qed.
Lemma actual s key a r t : proper s->has key a s->
 Unpack.actual s DegreeScan.scan (scan key) r t->DegreeResult.result s a 13 r t.
Proof.
 intros C X E. apply (DegreeResult.spec s a 13 r t ltac:(lia) C).
 eapply Unpack.arguments;[exact E|]. unfold scan;cbn [OPT_MMAP eval ref];unfold has in X;rewrite X;reflexivity.
Qed.
Lemma next s a r t : proper s->has r0 a s->run recount s r t->
 r=None /\ CellVars.apart [d0] s t /\ memory t=memory s /\
 (exists level,has d0 (raw level) t /\ deg (memory t) (be s) a level).
Proof.
 intros C X E. destruct (CellCall.actual_result _ _ _ _ _ _ _ C one E) as [(v&u&->&A&_&->)|(u&R&A&_)].
 - destruct (actual s r0 a _ _ C X A) as [Y (level&D&K)].
   injection K as ->. split;[reflexivity|split].
   + unfold Meter.later;apply CellVars.under;[left;reflexivity|apply CellVars.same;reflexivity].
   + split;[exact Y|exists level;split;[apply WordData.local|]].
     change (deg (memory u) (be s) a level);rewrite Y;exact D.
 - destruct (actual s r0 a _ _ C X A) as [_ (level&_&->)];contradiction.
Qed.
Lemma bind s a name key p r t : proper s->has name a s->
 run (DecCall key One DegreeScan.scan (scan name) p) s r t->
 exists level u h,proper u /\ memory u=memory s /\ be u=be s /\ deg (memory s) (be s) a level /\
 run p (Meter.later s key (V (raw level)) u) r h /\ t=restore key s h.
Proof.
 intros C X E. destruct (Unpack.binding_run _ _ _ _ _ _ _ _ C E) as (u&z&A&Y).
 destruct (actual s name a _ _ C X A) as [M (level&D&->)].
 destruct Y as [(v&h&F&_&T&->)|(R&_)];[|contradiction].
 injection F as <-. destruct A as (args&_&G). exists level,u,h.
 split;[exact (from_end _ _ _ _ _ C G)|split;[exact M|]].
 split;[exact (endian _ _ _ _ _ G)|auto].
Qed.
