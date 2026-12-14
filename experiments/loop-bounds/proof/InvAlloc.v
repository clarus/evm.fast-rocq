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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population InnerTrace Workspace AuxWrite AuxLoop Rotate OuterCore OuterBegin OuterTrace Lexical LexicalScan LexicalPlan HeapExact HeapChain EuclidSites EuclidReach InvCode.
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

Lemma written a s t : proper s->has r0 a s->Completion.run first s None t->ordinaryDomain a.
Proof.
 intros P A E.
 destruct (StoreFour.wrote s None t (ref r0) (InvCode.quad 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255) a
  (W 5544790254283102953) (W 13698472384431417117) (W 4628036095437277618)
  (W 2762764518496934255) (var _ _ _ A) ltac:(reflexivity) E) as [_ [_ K]].
 rewrite (proj2 P) in K;exact K.
Qed.
Lemma prepare a s : proper s->HeapChain.started a s->Lexical.scan sites InvCode.prepare s.
Proof.
 intros C X. split;[apply Lexical.quiet;reflexivity|]. intros t F.
 pose proof (outcome_ok _ _ _ _ C F) as P.
 pose proof (Workspace.passed _ _ _ (InvCode.keep s (InvCode.clear r0) _ eq_refl C F) X) as T.
 split;[apply Lexical.quiet;reflexivity|]. intros u H.
 pose proof (written a t u P (proj1 T) H) as K. apply (InvCode.after (layout a)).
 - unfold head;repeat constructor.
 - exact (safe_from _ K).
 - exact (Workspace.passed _ _ _ (InvCode.keep t InvCode.first _ eq_refl P H) T).
 - exact (outcome_ok _ _ _ _ P H).
Qed.
Lemma one key p s a : proper s->HeapExact.heap s a->
 (forall u,proper u->HeapExact.heap u (grow a)->
   Lexical.scan sites p (Meter.later s key (V a) u))->
 Lexical.scan sites (alloc key p) s.
Proof.
 intros C H K vs v u A F. injection A as <-.
 destruct (placed _ _ H _ _ C F) as [-> P]. exact (K u (from_end _ _ _ _ _ C F) P).
Qed.
Lemma six s : proper s->Lexical.scan sites (HeapChain.six InvCode.prepare) s.
Proof.
 intros C vs v u A F. injection A as <-.
 destruct (HeapExact.spec s 416 _ _ C F) as (a&_&->&P&_).
 set (g:=Meter.later s r0 (V a) u).
 apply (one r1 _ g (grow a) (from_end _ _ _ _ _ C F) P). intros u1 C1 P1.
 set (g1:=Meter.later g r1 (V (grow a)) u1).
 apply (one s0 _ g1 (grow (grow a)) C1 P1). intros u2 C2 P2.
 set (g2:=Meter.later g1 s0 (V (grow (grow a))) u2).
 apply (one s1 _ g2 (grow (grow (grow a))) C2 P2). intros u3 C3 P3.
 set (g3:=Meter.later g2 s1 (V (grow (grow (grow a)))) u3).
 apply (one quo _ g3 (grow (grow (grow (grow a)))) C3 P3). intros u4 C4 P4.
 set (g4:=Meter.later g3 quo (V (grow (grow (grow (grow a))))) u4).
 apply (one tmp _ g4 (grow (grow (grow (grow (grow a))))) C4 P4). intros u5 C5 P5.
 apply (prepare a);[exact C5|]. unfold started,pointers,layout. cbn [ra rb sa sb qc work].
 repeat split;repeat first [apply WordData.local|apply CellVars.later;[discriminate|]].
Qed.
Theorem checked : LexicalScan.checked sites (routine guestFn_fq12_inv).
Proof.
 intros s L. pose proof (Seen.ok _ _ L) as C. change (Lexical.scan sites owner s). rewrite InvCode.code.
 intros vs v u A F. exact (six (Meter.later s _ _ u) (from_end _ _ _ _ _ C F)).
Qed.
