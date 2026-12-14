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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice HeaderReturn HeapRoom HeapAddress LastDigit Triple.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep.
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
Import SpineBound.
Import TrieSilence.
Import FrameFields Completion Unpack WordData Spine.
Implicit Types (g worldB:World) (f:funname) (R:WorldFlow.relation).
Import Borrow Spine SpineWrite.
Import Borrow Spine SpineWrite WordData.
Import BorrowWrite Borrow.
Import BorrowPush.
Import BorrowStep.
Import BorrowLoop.
Import BorrowMark.
Import Borrow FrameFields Completion Unpack WordData Spine SpineWrite.
Implicit Types (len low off:N).
Import Partition.
Import Partition.
Implicit Types (keys:list varname).
Import Partition LowerWrite.
Import Partition.
Import Terminal.
Import Parsing.

Definition index := strlit "i".
Definition cond key k := if k=?1 then Cmp Lower (ref index) (ref key)
 else Cmp NotLower (ref key) (Op Add [ref index;lit k]).
Definition ceiling := Mapped.hi+3.
Definition data key otherkey a i len s := has index (W i) s /\ has key (W len) s /\ has otherkey a s.
Definition body key otherkey a k len p :=
 forall s i t,proper s->i<=Mapped.hi->i+k<=len->data key otherkey a i len s->
 run p s None t->i+k<=Mapped.hi /\ (len<=ceiling->pool s->stable s t).
Lemma guard s key k i len : 1<=k<=4->i<=Mapped.hi->len<2^64->has index (W i) s->has key (W len) s->
 Contract.test s (cond key k) (i+k<=?len).
Proof.
 intros A B M X Y. unfold cond. unfold Mapped.hi in B. destruct (k=?1) eqn:K.
 - apply N.eqb_eq in K;subst k. replace (i+1<=?len) with (i<?len)
   by (destruct (i+1<=?len) eqn:T,(i<?len) eqn:U;try reflexivity;
       rewrite ?N.ltb_lt,?N.ltb_ge in U;rewrite ?N.leb_le,?N.leb_gt in T;lia).
   apply WordData.lower;auto;lia.
 - apply WordData.atleast;[exact Y|apply add_n;[exact X|apply lit_ok]|lia|lia].
Qed.
Definition follows key otherkey k p :=
 motion (Plus (n2w k)) index p=Some true /\ motion unitUp key p=Some false /\
 motion unitUp otherkey p=Some false /\ Normally.check p=true.
Lemma advance s t key otherkey i len a k p : follows key otherkey k p->
 data key otherkey a i len s->run p s None t ->data key otherkey a (i+k) len t.
Proof.
 intros [M [X [Y _]]] [H [U V0]] [E _].
 pose proof (Affine.shift_var _ _ _ M _ _ H _ _ E Logic.I) as R.
 unfold W in R;rewrite word_add_n2w in R.
 exact (conj R (conj (Carried.shrinks _ _ X _ _ _ U E) (Carried.shrinks _ _ Y _ _ _ V0 E))).
Qed.
Lemma many key otherkey a len k p s i t : 1<=k<=4->len<2^64->
 follows key otherkey k p->body key otherkey a k len p->
 proper s->i<=Mapped.hi->data key otherkey a i len s->
 run (While (cond key k) p) s None t->
 len<=ceiling /\ (pool s->stable s t) /\ exists j,j<=Mapped.hi /\ data key otherkey a j len t.
Proof.
 intros A B M H. remember (len-i) as m eqn:J;revert i s J.
 induction m as [m IH] using (well_founded_induction N.lt_wf_0).
 intros i s J C D X E. pose proof (guard _ _ _ _ _ A D B (proj1 X) (proj1 (proj2 X))) as T.
 destruct (i+k<=?len) eqn:F.
 - apply N.leb_le in F.
   destruct (LoopCases.enter _ _ _ _ _ T E) as (z&u&G&U).
   assert (Y:viable z) by (destruct z as [[]|];try exact Logic.I;cbn [LoopCases.follow] in U;destruct U as [Y _];discriminate Y).
   pose proof (Normally.fall _ (proj2 (proj2 (proj2 M))) _ _ _ G Y) as K;subst z.
   destruct (H (dec_clock s) i u C D F X G) as [L P].
   destruct (IH (len-(i+k)) ltac:(lia) (i+k) u eq_refl (outcome_ok _ (dec_clock s) _ _ C G) L
    (advance (dec_clock s) _ _ _ _ _ _ _ _ M X G) U) as [Q [R S]].
   split;[exact Q|split;[intro V0|exact S]]. specialize (P Q V0). exact (Partition.chain s u t P (R (proj1 P))).
 - apply N.leb_gt in F. destruct (LoopCases.leave _ _ _ _ _ T E) as [_ ->].
   split;[unfold ceiling;lia|split;[apply Partition.id|exists i;auto]].
Qed.
