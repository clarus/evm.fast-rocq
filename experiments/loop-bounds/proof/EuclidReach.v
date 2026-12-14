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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population InnerTrace Workspace AuxWrite AuxLoop Rotate OuterCore OuterBegin OuterTrace Lexical LexicalScan LexicalPlan HeapExact HeapChain EuclidSites.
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

Lemma finish buf s : safe buf->pointers buf s->proper s->Lexical.scan sites EuclidCode.finish s.
Proof.
 intros A X P. split;[apply Lexical.quiet;reflexivity|].
 intros t F. destruct (AuxLoop.copy _ _ _ _ A X P F) as [_ [T _]].
 intros v B _. injection B as B;subst v. split.
 - apply (aux_bound buf _ A). exists 0;split;[lia|].
   split;[apply Workspace.init;[unfold free;repeat split;discriminate|exact T]|].
   split;[apply WordData.local|exact (outcome_ok _ _ _ _ P F)].
 - intros;apply Lexical.quiet;reflexivity.
Qed.
Lemma after buf gate s : safe buf->2<=gate<=13->OuterCore.ready buf gate s->proper s->
 Lexical.scan sites EuclidCode.both s.
Proof.
 intros A G H P. split;[exact (inner_bound _ _ _ A G H P)|].
 intros t E. destruct (OuterCore.inner _ _ _ _ _ A G H P E) as [_ [T _]].
 exact (finish _ _ A T (outcome_ok _ _ _ _ P E)).
Qed.
Lemma inverse buf gate level s : safe buf->2<=gate<=13->OuterCore.start buf gate level s->
 proper s->Lexical.scan sites lead_inv s.
Proof.
 intros A H [P [G [D J]]] C vs v u _ F.
 pose proof (proj2 (LocalCall.returned _ _ _ _ _ pure_fq_inv C F)) as M.
 pose proof (endian _ _ _ _ _ F) as B. pose proof (from_end _ _ _ _ _ C F) as K.
 set (g:=Meter.later s il v u).
 assert (X:OuterCore.ready buf gate g).
 { exists level,v;split;[|apply CellVars.put].
   split;[apply Workspace.bind;[unfold free;repeat split;discriminate|exact P]|].
   split;[apply FrameFields.other;[discriminate|exact G]|split;[apply FrameFields.other;[discriminate|exact D]|]].
   change (deg (memory u) (be u) (ra buf) level);rewrite M,B;exact J. }
 exact (after _ _ g A H X K).
Qed.
Lemma first buf gate level s : safe buf->2<=gate<=13->OuterCore.start buf gate level s->
 proper s->Lexical.scan sites before s.
Proof.
 intros A H X P. split;[apply Lexical.quiet;reflexivity|].
 intros t E. destruct (OuterBegin.after_clear _ _ _ _ _ A X P E) as [T [D [K J]]].
 intros v _ _. apply (inverse buf gate level _ A H).
 - split;[apply Workspace.init;[unfold free;repeat split;discriminate|exact T]|].
   split;[apply FrameFields.other;[discriminate|exact D]|split;[apply FrameFields.other;[discriminate|exact K]|exact J]].
 - exact (outcome_ok _ _ _ _ P E).
Qed.
Lemma second buf gate s : safe buf->2<=gate<=13->pointers buf s->has d1 (raw gate) s->
 proper s->Lexical.scan sites EuclidCode.second s.
Proof.
 intros A H X G C vs v u V0 F.
 pose proof (Recount.actual s r0 (ra buf) _ _ C (proj1 X) (ex_intro _ vs (conj V0 F))) as [M (level&J&K)].
 injection K as ->.
 exact (first _ _ _ (Meter.later s d0 (V (raw level)) u) A H
   (OuterBegin.start_after _ _ _ _ _ X G M (endian _ _ _ _ _ F) J) (from_end _ _ _ _ _ C F)).
Qed.
Lemma body buf s : safe buf->pointers buf s->proper s->Lexical.scan sites outer_body s.
Proof.
 intros A X C vs v u V0 F.
 pose proof (Recount.actual s r1 (rb buf) _ _ C (proj1 (proj2 X)) (ex_intro _ vs (conj V0 F))) as [_ (gate&J&K)].
 injection K as ->. set (g:=Meter.later s d1 (V (raw gate)) u).
 assert (T:pointers buf g) by (apply Workspace.bind;[unfold free;repeat split;discriminate|exact X]).
 assert (Y:has d1 (raw gate) g) by apply WordData.local.
 pose proof (proj1 J) as L. split;[apply Lexical.quiet;reflexivity|].
 intros t E. destruct (OuterBegin.test _ _ _ _ L Y E) as [[W _]|[_ [-> G]]];[discriminate|].
 exact (second _ _ g A (conj G L) T Y (from_end _ _ _ _ _ C F)).
Qed.
Lemma orbit s t : OuterTrace.ready s->proper s->Lexical.orbit (lit 1) outer_body s t->
 OuterTrace.ready t /\ proper t.
Proof.
 intros A P E. induction E as [|t u r O [B C] G H J];[auto|].
 split;[exact (OuterTrace.stays _ _ _ B C H J)|exact (proper_end _ _ _ _ H C)].
Qed.
Theorem loop s : OuterTrace.ready s->proper s->Lexical.scan sites outer s.
Proof.
 intros A P L. split.
 - intros n H. change (Allowances.cap sites outer=Some n) in H. rewrite cap_outer in H;injection H as <-;exact (OuterTrace.bound s A P).
 - intros t E _ _. destruct (orbit _ _ A P E) as [(buf&B&X) C].
   exact (body buf (dec_clock t) B X C).
Qed.
