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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances LastDigit ScratchArena BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushMove PushAlloc PushGrow PushInsert.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).
Import FrameCongruence.
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall Grade GradeTable.
Implicit Types (l:Level) (k n:N).
Import ChargeGas.
Implicit Types (Q:World->list Pair->Prop).
Import CoreWrites.
Import FrameLocal.
From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields FrameChain FrameLocal WordData.
Implicit Types (i j:N).
Import Trap.
Import PushCode.

Import PushWorld.
Import PushAlloc.

Lemma push s f fs i n v r t : proper s->chain (image s) f fs->ready (image s)->
 layout (image s) f fs i n->own s i v->shape_of v=Quartet.four->has cap (W n) s->
 run (Seq expand PushCode.tail) s r t->relevant r->success (image s) f i n r (image t).
Proof.
 intros C F X L S V0 A E R. pose proof (proj1 (proj1 F)) as P.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&B)].
 - destruct (PushGrow.expand_effect _ _ _ _ _ _ _ _ C P L S A Y R) as [U|[U _]];[left;exact U|contradiction].
 - destruct (PushGrow.expand_effect _ _ _ _ _ _ _ _ C P L S A Y Logic.I) as [(val&U&_)|[_ [M [j H]]]];[discriminate|].
   destruct (prepare _ _ _ _ _ _ _ L F X H) as (J&K&T&Z).
   destruct (PushInsert.tail_effect _ _ _ _ _ _ _ _ (proj1 Z) M V0 J K T B) as [[val D] I].
   right;exists val;split;[exact D|exists (image u),j;auto].
Qed.
Lemma body s f fs i n v r t : proper s->chain (image s) f fs->ready (image s)->
 layout (image s) f fs i n->content s v->shape_of v=Quartet.four->
 run PushCode.code s r t->relevant r->success (image s) f i n r (image t).
Proof.
 intros C F X L S V0 E R. pose proof (proj1 (proj1 F)) as P.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v0&u&B&_&G&->).
 rewrite (FrameStore.scalar s _ _ (exec f) _ P B),(proj1 (proj2 (proj2 L))) in G.
 set (s0:=set_var sp (V (W i)) s) in *.
 destruct (Unpack.scope _ _ _ _ _ _ _ G) as (v1&h&D&_&M&->).
 rewrite (FrameStore.scalar s0 _ _ (exec f) _ P D) in M.
 pose proof (proj1 (proj2 (proj2 (proj2 L)))) as K.
 change (FrameStore.read (image s0) (exec f) 232=W n) in K;rewrite K in M.
 set (s1:=set_var cap (V (W n)) s0) in *.
 assert (O:own s0 i v).
 { split;[apply WordData.local|]. unfold content,s0 in *;cbn [eval ref set_var set_locals locals] in *.
   rewrite FLOOKUP_UPDATE. destruct (decide _);[discriminate|exact S]. }
 assert (O1:own s1 i v) by (apply PushAlloc.set;[discriminate|discriminate|exact O]).
 exact (push s1 f fs i n v _ _ C F X L O1 V0 (WordData.local _ _ _) M R).
Qed.
Theorem spec : forall s f fs i n vs r t,proper s->chain (image s) f fs->ready (image s)->
  layout (image s) f fs i n->from s stack_push vs r t->relevant r->success (image s) f i n r (image t).
Proof.
 intros s f fs i n vs r t C F X L (p&loc&ret&A&E&_).
 unfold lookup_code in A;rewrite PushCode.lookup in A.
 cbn [Witness.binding guestFn_stack_push] in A. destruct (_ && _)%bool eqn:B in A;[|discriminate A].
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M. cbn [params] in M.
 destruct vs as [|v [|v1 vs]];repeat match goal with
 | L0:list.LIST_REL _ (_::_) _ |- _ => inversion L0;clear L0;subst end;
 try solve [inversion M|match goal with H:list.LIST_REL _ nil (_::_) |- _=>inversion H end].
 assert (T:shape_of v=Quartet.four) by (unfold Quartet.four;cbn [snd] in *;congruence).
 injection A as U V0 J0. subst p loc ret.
 match type of E with run _ ?u _ _ =>exact (body u f fs i n v _ _ C F X L eq_refl T E) end.
Qed.
Theorem checked Q : discipline Q->BasicGas.push_ok Q.
Proof. intro H. exact (PushWorld.ok _ H spec). Qed.
