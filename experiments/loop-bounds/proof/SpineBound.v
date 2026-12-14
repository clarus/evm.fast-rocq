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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop.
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
Import FrameFields WordData.
Implicit Types (e:exp 64) (i j k:N).
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (stk l:list (word 64)) (fuel:nat).
Import Spine.
Import SpineAlloc.
Import SpineWrite.
Implicit Types (ks:list varname) (strict:bool).
Import SpineStep.
Import SpineFlow.
Import SpinePush.
Import SpineLoop.

Definition condition := Octets.nz top.
Definition limits k p (cost:N->N->N) :=
 forall s stk,live (While condition p) s->stack k s stk->forall fuel,
 tally fuel condition p Population.single s<=cost (Spine.left k s) (depth stk).
Section Cost.
Variable k:N.
Variable p:prog 64.
Variable cost:N->N->N.
Hypothesis positive: forall x n:N,0<n->0<cost x n.
Hypothesis normal_step : Falls.plain p.
Hypothesis pays : forall s a l t,live p s ->stack k s (a::l) ->run p s None t ->
 exists stk,stack k t stk /\ cost (Spine.left k t) (depth stk)<cost (Spine.left k s) (depth (a::l)).
Theorem paid : limits k p cost.
Proof.
 intros s stk L I fuel. revert s stk L I. induction fuel as [|j IH];intros s stk L I;[apply N.le_0_l|].
 cbn [tally]. destruct (eval s condition) as [[[w]| | ]|] eqn:W;try apply N.le_0_l.
 destruct (negb _) eqn:T;[|apply N.le_0_l]. destruct (clock s=?0) eqn:G;[apply N.le_0_l|].
 assert (D:enabled condition s) by (exists w;auto).
 destruct stk as [|a l].
 { destruct (Octets.live _ _ D) as (x&Y&H). pose proof (proj1 I) as X. unfold has in X,Y.
   rewrite X in Y;injection Y as <-;discriminate H. }
 pose proof (positive (Spine.left k s) (depth (a::l)) ltac:(rewrite counted;lia)) as K.
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:E.
 unfold Population.single at 1. destruct (onward z) eqn:O;[|lia].
 pose proof (normal_step _ _ _ E ltac:(destruct z as [[]|];try discriminate O;exact Logic.I)) as A. subst z.
 pose proof (Successor.next _ _ _ _ L (Seen.body _ _ _ D)) as J.
 destruct (pays (dec_clock s) a l _ J (Spine.keeps k s (dec_clock s) _ (Spine.skip _ _) (proj1 I) I)
    (conj E normal)) as (b&B&R).
 change (cost (Spine.left k u) (depth b)<cost (Spine.left k s) (depth (a::l))) in R.
 specialize (IH u b (Successor.next _ _ _ _ L (Seen.again _ _ _ _ _ D E O)) B). lia.
Qed.
End Cost.
Theorem unwind k p : Falls.plain p->pops k p->limits k p (fun _ (n:N)=>n).
Proof.
 intros Q P. apply paid;[auto|exact Q|]. intros s a l t L I E.
 destruct (P _ _ _ _ L I E) as [H _]. exists l;split;[exact H|rewrite counted;lia].
Qed.
Theorem visit k p : Falls.plain p->moves k true [] p->limits k p (fun x n:N=>x+(x+n)).
Proof.
 intros Q P. apply paid;[intros;lia|exact Q|]. intros s a l t L I E.
 destruct (P _ _ _ L I ltac:(intros key H;contradiction) E) as (b&B&_&R).
 exists b;split;[exact B|exact (R eq_refl)].
Qed.
Eval vm_compute in (capacity 40,2*capacity 48,capacity 88).
