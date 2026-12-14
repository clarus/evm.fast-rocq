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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population InnerTrace Workspace AuxWrite AuxLoop Rotate OuterCore.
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

Lemma clear buf s r t : safe buf->pointers buf s->proper s->run clear_q s r t->
 r=None /\ locals t=locals s /\ limited (qc buf) 416 (memory s) (memory t).
Proof.
 intros A X C E. pose proof (proj1 (proj2 (proj2 (proj1 A)))) as K.
 pose proof (proj1 (proj2 (proj2 X))) as P.
 destruct (Unpack.direct (Some None) _ _ _ _ _ C E) as (u&z&(vs&F&G)&Y).
 cbn [OPT_MMAP] in F;rewrite (var _ _ _ P),(lit_ok s 416) in F;injection F as J;subst vs.
 assert (U:PaintLoop.set_up (qc buf) 416) by (split;[exact K|lia]).
 destruct (PaintEffect.zero _ _ _ _ _ U G) as [-> [_ [_ L]]].
 destruct Y as [(v&_&[-> ->])|(H&_)];[|contradiction].
 split;[reflexivity|split;[reflexivity|exact L]].
Qed.
Lemma after_clear buf s gate level t : safe buf->OuterCore.start buf gate level s->proper s->
 run clear_q s None t->OuterCore.start buf gate level t.
Proof.
 intros A [P [G [D J]]] C E. destruct (clear _ _ _ _ A P C E) as [_ [L M]].
 split;[exact (Workspace.passed _ _ _ L P)|split;[exact (CellVars.read_set _ _ _ _ G L)|]].
 split;[exact (CellVars.read_set _ _ _ _ D L)|].
 rewrite (ByteView.order _ _ _ _ E).
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 A)))))) as H.
 exact (Degree.stable _ _ _ _ _ (proj1 (proj1 A)) (Buffer.apart _ _ _ _ H M) J).
Qed.
Lemma init buf s gate level r t : safe buf->2<=gate<=13->OuterCore.start buf gate level s->
 proper s->run before s r t->done buf gate r t.
Proof.
 intros A H X C E.
 destruct (LoopCases.seq _ _ _ _ _ (fun z u B=>proj1 (clear _ _ _ _ A (proj1 X) C B)) E) as (u&B&D).
 exact (OuterCore.read _ _ _ _ _ _ A H (after_clear _ _ _ _ _ A X C B) (outcome_ok _ _ _ _ C B) D).
Qed.
Lemma start_after buf s gate level t : pointers buf s->has d1 (raw gate) s->
 memory t=memory s->be t=be s->deg (memory s) (be s) (ra buf) level->
 OuterCore.start buf gate level (Meter.later s d0 (V (raw level)) t).
Proof.
 intros P G M B J.
 split;[apply Workspace.bind;[unfold free;repeat split;discriminate|exact P]|].
 split;[apply FrameFields.other;[discriminate|exact G]|split;[apply WordData.local|]].
 change (deg (memory t) (be t) (ra buf) level);rewrite M,B;exact J.
Qed.
Lemma second buf s gate r t : safe buf->2<=gate<=13->pointers buf s->has d1 (raw gate) s->
 proper s->run EuclidCode.second s r t->done buf gate r t.
Proof.
 intros A H P G C E. destruct (Recount.bind s (ra buf) r0 d0 _ _ _ C (proj1 P) E) as
 (level&u&h&K&M&B&J&F&->).
 apply OuterCore.close;[unfold free;repeat split;discriminate|].
 exact (init _ (Meter.later s _ _ u) _ _ _ _ A H (start_after _ _ _ _ _ P G M B J) K F).
Qed.
Lemma test s gate r t : gate<=13->has d1 (raw gate) s->run exit s r t->
 (r=Some panSem.Break /\ gate<=1) \/ (r=None /\ t=s /\ 2<=gate).
Proof.
 intros H G E. pose proof (Unpack.choice _ _ _ _ _ _ _ (DegreeSigned.halted _ _ G H) E) as U.
 destruct (gate<=?1) eqn:B.
 - apply N.leb_le in B;left;split;[exact (proj1 (LoopCases.breaking _ _ _ U))|exact B].
 - apply N.leb_gt in B;destruct (LoopCases.skip _ _ _ U) as [-> ->];right;split;[reflexivity|split;[reflexivity|lia]].
Qed.
Lemma exit_or_step buf s gate r t : safe buf->gate<=13->pointers buf s->has d1 (raw gate) s->
 proper s->run EuclidCode.start s r t->r=Some panSem.Break \/ (2<=gate /\ done buf gate r t).
Proof.
 intros A H P G C E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)].
 - destruct (test _ _ _ _ H G Y) as [[Z _]|[Z _]];[left;exact Z|contradiction].
 - destruct (test _ _ _ _ H G Y) as [[Z _]|[_ [-> K]]];[discriminate|].
   right;split;[exact K|]. exact (second _ _ _ _ _ A (conj K H) P G C F).
Qed.
Theorem step buf s gate r t : safe buf->pointers buf s->proper s->
 deg (memory s) (be s) (rb buf) gate->run outer_body s r t->r=Some panSem.Break \/ (2<=gate /\ done buf gate r t).
Proof.
 intros A P C D E. destruct (Recount.bind s (rb buf) r1 d1 _ _ _ C (proj1 (proj2 P)) E) as
 (level&u&h&K&M&B&J&F&->).
 assert (level=gate) by exact (Degree.unique _ _ _ _ _ _ J D);subst level.
 set (g:=Meter.later s d1 (V (raw gate)) u) in *.
 assert (T:pointers buf g) by (apply Workspace.bind;[unfold free;repeat split;discriminate|exact P]).
 destruct (exit_or_step buf g gate _ _ A (proj1 D) T (WordData.local _ _ _) K F) as [R|[D0 R]];[left;exact R|].
 right;split;[exact D0|]. apply OuterCore.close;[unfold free;repeat split;discriminate|exact R].
Qed.
