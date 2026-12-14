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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence.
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

Lemma neutral s t a len : pool s ->fits a len ->PaintCode.delta a len s t -> stable s t.
Proof.
 intros P M [G [_ T]]. apply Partition.flat;[exact P|]. split;[exact G|].
 intros b H. apply T. unfold Buffer.within,fits in *;lia.
Qed.
Lemma after s t r p q : run (Seq p q) s r t ->Normally.check p=true ->
 viable r ->exists u,run p s None u /\ run q u r t.
Proof.
 intros E H K. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|X];
 [contradiction (W (Normally.fall _ H _ _ _ Y K))|exact X].
Qed.
Lemma field s key a i e w t : pool s->w2n a+i<line->has key a s->gives s e w->
 run (put key i e) s None t->stable s t /\ locals t=locals s.
Proof.
 intros P K A B E. pose proof Partition.bounded.
 destruct (BorrowWrite.field_saved key i _ a _ _ _ (i+1) ltac:(lia) ltac:(lia) A B E) as (G&L&M).
 split;[|exact L]. apply flat;[exact P|split;[exact G|intros;apply M;right;lia]].
Qed.
Lemma any s key a i e t : pool s->w2n a+i<line->has key a s->
 (forall v,eval s e=Some v->shape_of v=One) ->run (put key i e) s None t ->
 stable s t /\ locals t=locals s.
Proof.
 intros P M A H E. assert (exists w,gives s e w) as (w&W).
 { destruct E as [E _]. unfold put in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s (SpineWrite.field _ _)) as [[[u]| | ]|];try discriminate E.
   destruct (eval s e) as [v|] eqn:Q;[|discriminate E]. specialize (H _ eq_refl).
   destruct v as [[w]| | ];try discriminate H. exists w;exact Q. }
 exact (field _ _ _ _ _ _ _ P M A W E).
Qed.
Definition nd := strlit "nd".
Definition fill len keys p :=
 forall s a v t,proper s->pool s->room a len->has nd a s->TableGuard.one keys s->
 run p s (Some (panSem.Return v)) t ->v=V a /\ stable s t.
Lemma put_field len keys i e p : i<len->TableWrites.small keys e=true->
 fill len keys p->fill len keys (Seq (put nd i e) p).
Proof.
 intros A B M s a v t C P U H X E.
 destruct (after _ _ _ _ _ E eq_refl Logic.I) as (u&F&J).
 destruct (any s nd a i _ _ P ltac:(unfold room in U;lia) H (fun v=>TableWrites.single _ _ _ v B X) F) as [K R].
 assert (Y:TableGuard.one keys u) by (unfold TableGuard.one;rewrite R;exact X).
 destruct (M u a v t (outcome_ok _ _ _ _ C F) (proj1 K) U (CellVars.read_set _ _ _ _ H R) Y J) as [V0 G].
 exact (conj V0 (Partition.chain _ _ _ K G)).
Qed.
Lemma finish len keys : fill len keys (panLang.Return (ref nd)).
Proof.
 intros s a v t C P U H X E.
 destruct (LoopCases.ret _ _ _ _ _ (WordData.var _ _ _ H) E) as [Y ->]. injection Y as <-.
 split;[reflexivity|exact (Partition.id s P)].
Qed.
Lemma zero p : fill 176 [] p ->
 fill 176 [] (Seq (FrameCode.issue (strlit "memzero") [ref nd;lit 176]) p).
Proof.
 intros M s a v t C P U H X E. destruct (after _ _ _ _ _ E eq_refl Logic.I) as (u&F&J).
 destruct (FrameCall.regular _ _ _ _ C F) as (vs&h&A&(w&B)&->).
 cbn [OPT_MMAP] in A. change (eval s (ref nd)=Some (V a)) in H. rewrite H in A. injection A as <-.
 assert (Y:PaintLoop.set_up a 176) by (pose proof Partition.bounded;unfold room in U;unfold PaintLoop.set_up,Buffer.area;lia).
 destruct (PaintEffect.zero _ _ _ _ _ Y B) as [_ T].
 pose proof (neutral _ _ _ _ P (proj1 U) T) as K.
 destruct (M (set_locals (locals s) h) a v t (outcome_ok _ _ _ _ C F) (proj1 K) U H X J) as [V0 G].
 exact (conj V0 (Partition.chain _ (set_locals (locals s) h) _ K G)).
Qed.
