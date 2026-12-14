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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population InnerTrace Workspace.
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

Definition start buf i coef s := pointers buf s /\ has jx (W i) s /\ data s qa coef.
Lemma branch buf i coef s r t : safe buf->i<13->start buf i coef s->proper s->
 run update_aux s r t->r=None /\ locals t=locals s /\ limited (work buf) 416 (memory s) (memory t).
Proof.
 intros [_ [_ [[B _] [[A _] [_ [G _]]]]]] K [[_ [_ [_ [_ [H D]]]]] [I X]] C E.
 destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&U);destruct (negb _).
 - assert (V0:OPT_MMAP (eval s) sub_args=Some (SubResult.args (work buf) (sb buf) coef i (12-i))).
   { unfold sub_args,SubResult.args;cbn [OPT_MMAP].
     rewrite (WordData.sub_n _ _ _ _ _ (lit_ok s 12) (var _ _ _ I) ltac:(lia) ltac:(lia)),
      (var _ _ _ D),(var _ _ _ H),(CellVars.field _ _ _ X),(var _ _ _ I). reflexivity. }
   destruct (SubResult.call _ _ coef i (12-i) _ _ _ _ A B (Buffer.linked _ _ G)
     ltac:(lia) C V0 U) as [-> [L [M _]]].
   split;[reflexivity|split;[exact L|apply (SubLoop.widen _ (i+(12-i)+1));[lia|exact M]]].
 - destruct (LoopCases.skip _ _ _ U) as [-> ->]. split;[reflexivity|split;[reflexivity|apply Buffer.same]].
Qed.
Definition progress buf i s r t := remain buf s r t /\ has jx (W (i+1)) t.
Lemma step buf i coef s r t : safe buf->i<13->start buf i coef s->proper s->
 run aux_step s r t->progress buf i s r t.
Proof.
 intros A K H C E.
 destruct (LoopCases.seq _ _ _ _ _ (fun z u D=>proj1 (branch _ _ _ _ _ _ A K H C D)) E) as (u&B&D).
 destruct (branch _ _ _ _ _ _ A K H C B) as [_ [L M]].
 pose proof (CellVars.read_set _ _ _ _ (proj1 (proj2 H)) L) as J.
 destruct (LoopCases.set _ _ _ _ _ _ (add_n _ _ _ _ _ (var _ _ _ J) (lit_ok u 1)) D) as [-> ->].
 split;[|apply WordData.local]. split;[reflexivity|split;[|exact M]].
 apply Workspace.init;[unfold free;repeat split;discriminate|exact (Workspace.passed _ _ _ L (proj1 H))].
Qed.
Lemma aux_called buf i coef s r t : safe buf->i<13->start buf i coef s->proper s->
 run aux_call s r t->progress buf i s r t.
Proof.
 intros A K H C E.
 assert (V0:OPT_MMAP (eval s) [ref qa]=Some [coef]).
 { cbn [OPT_MMAP];rewrite (CellVars.field _ _ _ (proj2 (proj2 H)));reflexivity. }
 destruct (CellCall.pure_call _ _ _ _ _ _ _ _ _ C pure_u256_is_zero V0 E) as (v&u&h&_&_&P&M&_&F&->).
 set (g:=Meter.later s qz v u) in *.
 destruct H as [X [I Y]].
 assert (D:start buf i coef g).
 { split;[apply Workspace.bind;[unfold free;repeat split;discriminate|exact X]|].
   split;[apply FrameFields.other;[discriminate|exact I]|apply CellVars.other;[discriminate|exact Y]]. }
 destruct (step buf i coef g _ _ A K D P F) as [[-> [L W0]] J].
 split;[|apply FrameFields.save;[discriminate|exact J]]. split;[reflexivity|split].
 - apply Workspace.close;[unfold free;repeat split;discriminate|exact L].
 - rewrite <-M;exact W0.
Qed.
Lemma update buf i s r t : safe buf->i<13->pointers buf s->has jx (W i) s->proper s->
 run aux s r t->progress buf i s r t.
Proof.
 intros A K X I C E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&F&->).
 set (g:=set_var qa v s) in *.
 assert (D:start buf i v g).
 { split;[apply Workspace.init;[unfold free;repeat split;discriminate|exact X]|].
   split;[apply FrameFields.other;[discriminate|exact I]|apply CellVars.put]. }
 destruct (aux_called buf i v g _ _ A K D C F) as [[-> [L W0]] J].
 split;[|apply FrameFields.save;[discriminate|exact J]]. split;[reflexivity|split].
 - apply Workspace.close;[unfold free;repeat split;discriminate|exact L].
 - exact W0.
Qed.
