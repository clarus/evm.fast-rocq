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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushMove.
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

Definition content s v := eval s (ref valname)=Some v.
Definition own s i v := has sp (W i) s /\ content s v.
Lemma set s i v key val : key<>sp->key<>valname->own s i v->own (set_var key val s) i v.
Proof.
 intros P Q0 [S H];split;[apply FrameFields.other;[congruence|exact S]|].
 unfold content in *;cbn [eval ref set_var set_locals locals] in *. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma end_scope s t i v key : key<>sp->key<>valname->own t i v->own (restore key s t) i v.
Proof.
 intros P Q0 [S H];split;[apply FrameFields.save;[congruence|exact S]|].
 unfold content in *;cbn [eval ref restore set_locals locals] in *. rewrite FLOOKUP_pan_res_var_thm. destruct (decide _);congruence.
Qed.
Lemma transfer s t i v : locals t=locals s->own s i v->own t i v.
Proof.
 unfold own,has,content;cbn [eval ref];intros L H;rewrite L;exact H.
Qed.
Definition outcome s f i n v r t :=
 r=None /\ own t i v /\ exists j,prepared (image s) f i n (image t) j.
Lemma alloc s f fs i n v r t : proper s->ptr (image s) ev (exec f)->
 layout (image s) f fs i n->own s i v->i=n->n<1024->has ncap (W (widened n)) s->
 run alloc_stack s r t->relevant r->outcome s f i n v r t.
Proof.
 intros C P L S I N0 A E R.
 destruct L as [B [D [_ [_ [_ [a [T U]]]]]]].
 destruct (Unpack.binding_run _ _ _ _ _ _ _ _ C E) as (u&z&(vs&F&G)&Y).
 pose proof (LastDigit.mul _ _ _ 32 (var _ _ _ A)) as K.
 cbn [OPT_MMAP] in F;unfold times in F;unfold gives in K;rewrite K in F;injection F as J;subst vs.
 assert (H:relevant z) by (destruct Y as [(val&h&->&_)|(_&->&_)];[exact Logic.I|exact R]).
 destruct (Scratch.spec _ _ _ _ _ C T G H) as [-> M].
 destruct Y as [(val&h&Y&_&X&->)|(H0&_)];[|contradiction].
 injection Y as Y;subst val.
 set (w:=Scratch.fresh a (widened n*32)) in *.
 set (s0:=Meter.later s ns (V w) u) in *.
 assert (O:own s0 i v) by (unfold s0,Meter.later;apply set;[discriminate|discriminate|exact S]).
 assert (P0:ptr (image s0) ev (exec f)).
 { change (ptr (image u) ev (exec f)). apply (PushWorld.reserve _ _ _ (f_equal FrameFields.reg M));[discriminate|exact P]. }
 assert (A0:has ncap (W (widened n)) s0) by (unfold s0,Meter.later;apply FrameFields.other;[discriminate|exact A]).
 assert (W0:has ns w s0) by apply WordData.local.
 pose proof (PushWorld.raised n ltac:(lia)) as X0.
 assert (R0:PaintLoop.set_up w (i*32)).
 { split;[exact (proj1 (open_room _ _ (widened n*32) (i*32) U ltac:(lia) ltac:(lia)))|lia]. }
 destruct (PushMove.moved s0 f w i (widened n) _ _ (from_end _ _ _ _ _ C G) P0 W0 (proj1 O) A0 R0 X)
 as [-> [Y0 [m [H1 [H2 H3]]]]].
 split;[reflexivity|split].
 - apply end_scope;[discriminate|discriminate|exact (transfer _ _ _ _ Y0 O)].
 - exists (widened n). change (prepared (image s) f i n (image h) (widened n)).
   rewrite H3. apply grew;[exact I|exact N0|exact T|]. split.
   + rewrite H1;exact (f_equal FrameFields.reg M).
   + change (Buffer.limited w (i*32) (mem (image u)) (mem m)) in H2;rewrite M in H2;exact H2.
Qed.
