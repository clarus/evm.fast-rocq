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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population InnerTrace Workspace AuxWrite AuxLoop Rotate OuterCore OuterBegin.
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

Definition ready s := exists buf,safe buf /\ pointers buf s.
Theorem count fuel buf s gate : safe buf->pointers buf s->proper s->
 deg (memory s) (be s) (rb buf) gate->
 tally fuel (lit 1) outer_body Population.single s<=N.max 1 gate.
Proof.
 revert buf s gate. induction fuel as [|fuel IH];intros buf s gate A H C D;[apply N.le_0_l|].
 cbn [tally eval lit]. change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true.
 cbn beta iota. destruct (clock s=?0);[apply N.le_0_l|].
 destruct (evaluate (outer_body,dec_clock s)) as [z u] eqn:E.
 unfold Population.single at 1. destruct (onward z) eqn:L;[|change (1<=N.max 1 gate);lia].
 assert (R:good z) by (destruct z as [[]|];try discriminate;split;discriminate).
 destruct (OuterBegin.step buf (dec_clock s) gate _ _ A H C D (conj E R)) as [-> |[K [_ [U (low&X&V0)]]]];[discriminate|].
 specialize (IH _ _ _ (upright _ A) U (proper_end _ _ _ _ E C) V0).
 change (1+tally fuel (lit 1) outer_body Population.single u <=N.max 1 gate).
 lia.
Qed.
Theorem bound s : ready s->proper s->forall fuel,tally fuel (lit 1) outer_body Population.single s<=13.
Proof.
 intros (buf&A&H) C fuel. destruct (Degree.choose (memory s) (be s) (rb buf) 13) as [gate D].
 eapply N.le_trans;[exact (count _ _ _ _ A H C D)|]. pose proof (proj1 D);lia.
Qed.
Theorem stays s r t : ready s->proper s->evaluate (outer_body,dec_clock s)=(r,t)->
 onward r=true->ready t.
Proof.
 intros (buf&A&H) C E L. destruct (Degree.choose (memory s) (be s) (rb buf) 13) as [gate D].
 assert (R:good r) by (destruct r as [[]|];try discriminate;split;discriminate).
 destruct (OuterBegin.step buf (dec_clock s) gate _ _ A H C D (conj E R)) as [-> |[_ [_ [U _]]]];[discriminate|].
 exists (rotate buf);split;[exact (upright _ A)|exact U].
Qed.
