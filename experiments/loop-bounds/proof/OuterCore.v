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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population InnerTrace Workspace AuxWrite AuxLoop Rotate.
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

Definition start buf gate level s :=
 pointers buf s /\ has d1 (raw gate) s /\ has d0 (raw level) s /\
 deg (memory s) (be s) (ra buf) level.
Definition done buf gate r t :=
 r=None /\ pointers (rotate buf) t /\
 exists low,low<gate /\ deg (memory t) (be t) (rb (rotate buf)) low.
Lemma close buf gate key s r t : free key->done buf gate r t->done buf gate r (restore key s t).
Proof.
 intros A [Z [X [low [H D]]]]. split;[exact Z|split;[exact (Workspace.close _ _ _ _ A X)|]].
 exists low;split;[exact H|exact D].
Qed.
Definition ready buf gate s :=
 exists level linv, start buf gate level s /\ data s il linv.
Lemma inner buf gate s r t : safe buf->2<=gate<=13->ready buf gate s->proper s->
 run EuclidCode.inner s r t->
 r=None /\ pointers buf t /\ (exists low,low<gate /\ deg (memory t) (be t) (ra buf) low) /\
 InnerTrace.observed s InnerTrace.cap.
Proof.
 intros A H (level&linv&[P [G [D J]]]&Y) C E.
 destruct P as [X [B [Q0 Z]]].
 assert (I:current (ra buf) (rb buf) (qc buf) gate (be s) (top (memory s) (rb buf) gate) linv
    level (key (memory s) (ra buf) level) s).
 { split;[split;[unfold variables;auto 7|exact D]|auto]. }
 destruct (InnerTrace.bound _ _ _ _ _ _ _ _ _ _ _ _ (proj1 A) H C I E)
  as [-> [M [(low&k&[_ [V0 [_ [R _]]]]&W0) L]]].
 split;[reflexivity|split;[apply (Workspace.survives _ _ _ M);unfold pointers;auto 7|]].
 split;[exists low;split;[exact W0|rewrite V0;exact R]|exact L].
Qed.
Lemma after buf gate s r t : safe buf->2<=gate<=13->ready buf gate s->proper s->
 run EuclidCode.both s r t->done buf gate r t.
Proof.
 intros A H X C E.
 destruct (LoopCases.seq _ _ _ _ _ (fun z u B=>proj1 (inner _ _ _ _ _ A H X C B)) E) as (u&B&D).
 destruct (inner _ _ _ _ _ A H X C B) as [_ [T [(low&K&G) _]]].
 destruct (Rotate.finished _ _ _ _ A T (outcome_ok _ _ _ _ C B) D) as [-> [Y R]].
 split;[reflexivity|split;[exact Y|exists low;split;[exact K|]]].
 change (deg (memory t) (be t) (ra buf) low). rewrite (ByteView.order _ _ _ _ D).
 pose proof (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 A)))))) as U.
 exact (Degree.stable _ _ _ _ _ (proj1 (proj1 A)) (Buffer.apart _ _ _ _ U R) G).
Qed.
Lemma inv buf gate level s v r t : safe buf ->2<=gate<=13->start buf gate level s->
 data s lv v ->proper s->run lead_inv s r t->done buf gate r t.
Proof.
 intros A H [P [G [D J]]] V0 C E.
 assert (U:OPT_MMAP (eval s) [ref lv]=Some [v]) by (cbn [OPT_MMAP];rewrite (CellVars.field _ _ _ V0);reflexivity).
 destruct (CellCall.pure_call _ _ _ _ _ _ _ _ _ C pure_fq_inv U E) as (linv&u&h&_&_&K&M&B&F&->).
 set (g:=Meter.later s il linv u) in *.
 assert (X:ready buf gate g).
 { exists level,linv;split;[|apply CellVars.put].
   split;[apply Workspace.bind;[unfold free;repeat split;discriminate|exact P]|].
   split;[apply FrameFields.other;[discriminate|exact G]|split;[apply FrameFields.other;[discriminate|exact D]|]].
   change (deg (memory u) (be u) (ra buf) level);rewrite M,B;exact J. }
 apply close;[unfold free;repeat split;discriminate|exact (after _ _ g _ _ A H X K F)].
Qed.
Lemma read buf gate level s r t : safe buf->2<=gate<=13->start buf gate level s->
 proper s->run lead_read s r t->done buf gate r t.
Proof.
 intros A H [P [G [D J]]] C E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&F&->).
 set (g:=set_var lv v s) in *.
 assert (X:start buf gate level g).
 { split;[apply Workspace.init;[unfold free;repeat split;discriminate|exact P]|].
   split;[apply FrameFields.other;[discriminate|exact G]|split;[apply FrameFields.other;[discriminate|exact D]|exact J]]. }
 apply close;[unfold free;repeat split;discriminate|exact (inv _ _ _ g v _ _ A H X (CellVars.put _ _ _) C F)].
Qed.
