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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount.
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

Lemma store s a b quot gate level linv coef r t :
 geometry a b quot->range gate level ->view a b quot gate linv level s->
 data s cf coef->shape_of coef=four->run EuclidCode.store s r t->
 r=None /\ locals t=locals s /\ limited quot 416 (memory s) (memory t).
Proof.
 intros [_ [_ [Q0 _]]] [[L H] K] [[_ [_ [P [G _]]]] D] A B E.
 pose proof (DegreeSigned.offset _ _ _ D G ltac:(lia) K) as U.
 pose proof (addr _ _ _ _ _ P U) as X.
 destruct (StoreFour.effect _ _ _ _ _ _ _ X (CellVars.field _ _ _ A) B
    (aligned quot (level-gate) Q0 ltac:(lia)) E) as [-> [Y [F _]]].
 split;[reflexivity|split;[exact Y|exact (Buffer.store quot (level-gate) _ _ Q0 ltac:(lia) F)]].
Qed.
Lemma sub s a b quot gate level linv coef r t :
 geometry a b quot->range gate level ->view a b quot gate linv level s->
 data s cf coef->proper s->run EuclidCode.subtract s r t->
 r=None /\ locals t=locals s /\
 SubLoop.last a b coef (level-gate) (gate-1) (memory s) (memory t).
Proof.
 intros [X [Y [_ [Z _]]]] [[L H] K] [[P [R [_ [G _]]]] D] A C E.
 pose proof (DegreeSigned.offset _ _ _ D G ltac:(lia) K) as U.
 refine (SubResult.call a b coef (level-gate) (gate-1) _ _ _ _ X Y Z ltac:(lia) C _ E).
 unfold SubResult.args;cbn [OPT_MMAP].
 unfold gives in U. rewrite (var _ _ _ P),(var _ _ _ R),(CellVars.field _ _ _ A),U,(var _ _ _ G).
 rewrite (previous gate ltac:(lia) ltac:(lia));reflexivity.
Qed.
Lemma keep s t a b quot gate linv level :
 view a b quot gate linv level s->locals t=locals s->view a b quot gate linv level t.
Proof. unfold view,variables,has,data. intros X H;rewrite H;exact X. Qed.
Definition done a b quot gate level coef s r t :=
 r=None /\ CellVars.apart [d0] s t /\
 (exists low,has d0 (raw low) t /\ deg (memory t) (be s) a low /\
  reduced a b quot gate level coef (memory s) (memory t)).
Theorem advance s a b quot gate level linv coef r t :
 geometry a b quot->range gate level ->view a b quot gate linv level s->
 data s cf coef->shape_of coef=four->proper s->run EuclidCode.advance s r t->
 done a b quot gate level coef s r t.
Proof.
 intros H K J A B C E.
 destruct (LoopCases.seq _ _ _ _ _ (fun z u D=>proj1 (store _ _ _ _ _ _ _ _ _ _ H K J A B D)) E) as (u&F&G).
 destruct (store _ _ _ _ _ _ _ _ _ _ H K J A B F) as [_ [L X]].
 pose proof (outcome_ok _ _ _ _ C F) as P.
 pose proof (keep _ _ _ _ _ _ _ _ J L) as J1.
 assert (A1:data u cf coef) by (unfold data;rewrite L;exact A).
 destruct (LoopCases.seq _ _ _ _ _ (fun z h D=>proj1 (sub _ _ _ _ _ _ _ _ _ _ H K J1 A1 P D)) G) as (h&M&N0).
 destruct (sub _ _ _ _ _ _ _ _ _ _ H K J1 A1 P M) as [_ [R Y]].
 pose proof (outcome_ok _ _ _ _ P M) as P1.
 pose proof (proj1 (proj1 (keep _ _ _ _ _ _ _ _ J1 R))) as W0.
 destruct (Recount.next _ _ _ _ P1 W0 N0) as [-> [T [U (low&V0&D)]]].
 split;[reflexivity|split].
 - eapply CellVars.join;[apply (CellVars.same s h);congruence|exact T].
 - exists low;split;[exact V0|split].
   + rewrite (ByteView.order _ _ _ _ M),(ByteView.order _ _ _ _ F) in D;exact D.
   + exists (memory u);split;[exact X|rewrite U;exact Y].
Qed.
