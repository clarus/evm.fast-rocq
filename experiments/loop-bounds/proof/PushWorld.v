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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode.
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

Definition kept_frame m m1 f fs :=
 chain m1 f fs /\ ready m1 /\ total m1 (f::fs)=total m (f::fs).
Lemma trans m m1 m2 f fs : kept_frame m m1 f fs->kept_frame m1 m2 f fs->kept_frame m m2 f fs.
Proof. unfold kept_frame;intros [_ [_ A]] [B [C D]];rewrite A in D;auto. Qed.
Lemma ordinary m f fs j a : chain m f fs->ready m->j<280->j<>104->j<>64->j<>192->
 kept_frame m (change m f j a) f fs.
Proof.
 intros C R B D G S. split;[exact (proj1 (holds _ _ _ _ _ C B))|].
 split;[exact (still _ _ (active_same _ _ _ _ _ C B D) R)|exact (level _ _ _ _ _ C B D G S)].
Qed.
Lemma protect m m1 a n fs : excludes fs a n ->Buffer.limited a n (mem m) (mem m1)->preserved m m1 fs.
Proof. intros E L f I w W0. apply L;exact (E f I w W0). Qed.
Definition same_key m m1 := forall key,key<>Scratch.arena->forall a,ptr m key a->ptr m1 key a.
Lemma reserve m m1 a : FrameFields.reg m1=FrameFields.reg (Scratch.reserve m a) ->same_key m m1.
Proof.
 unfold same_key,ptr;intros E key H w P.
 rewrite E;cbn [Scratch.reserve FrameFields.reg]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma guarded m m1 f fs : chain m f fs->ready m->same_key m m1->
 preserved m m1 (f::fs)->kept_frame m m1 f fs.
Proof.
 intros C R K H. pose proof (proj1 C) as F. destruct C as [[E G] [D [L [x X]]]].
 assert (Y:current m1 f) by (split;apply K;[discriminate|exact E|discriminate|exact G]).
 split.
 - split;[exact Y|split;[exact D|]]. split.
   + exact (retain _ _ _ _ (link_eq _ _ _ _ H) (shrink _ _ _ _ H) L).
   + exists x;apply K;[discriminate|exact X].
 - split;[|exact (FrameCongruence.saved _ _ _ H)].
   apply (proj2 (on _ _ Y));unfold FrameChain.awake.
   rewrite (ck _ _ _ _ 32 H),(ex _ _ _ _ 104 H) by lia.
   exact (proj1 (on _ _ F) R).
Qed.
Lemma open_room fs a n k : pooled fs a -> k<=n->n<=32768->
 storage fs (Scratch.fresh a n) k.
Proof.
 intros [P U] B C. destruct (Scratch.room a n ltac:(lia)) as [H D]. pose proof (word_span a).
 split;[unfold Buffer.area;split;[lia|exact D]|]. intros f I w G.
 specialize (U f I w G). unfold Buffer.within. lia.
Qed.
Lemma raised n : 1<=n<1024 -> n<widened n<=1024.
Proof. unfold widened;lia. Qed.
Lemma prepare m f fs i n m1 j : layout m f fs i n->chain m f fs->ready m->
 prepared m f i n m1 j->
 i<j /\ j<=1024 /\ storage (f::fs) (stack m1 f) (j*32) /\ kept_frame m m1 f fs.
Proof.
 intros [B [N0 [S [K [G [a [P U]]]]]]] C R A. destruct A as [L|b m2 Y H T [D Z]].
 - split;[exact L|split;[lia|split;[exact G|unfold kept_frame;auto]]].
 - assert (a=b) by (unfold FrameFields.ptr in P,T;rewrite P in T;injection T;auto);subst b.
   pose proof (raised n ltac:(lia)) as W0.
   assert (V0:kept_frame m m2 f fs).
   { apply guarded;[exact C|exact R|exact (reserve _ _ _ D)|].
     exact (protect _ _ _ _ _ (proj2 (open_room _ _ (widened n*32) (i*32) U ltac:(lia) ltac:(lia))) Z). }
   split;[lia|split;[lia|split]].
   + unfold stack,update,change;rewrite FrameStore.elsewhere by lia;rewrite FrameStore.same.
     exact (open_room _ _ (widened n*32) (widened n*32) U ltac:(lia) ltac:(lia)).
   + eapply (trans _ _ _ _ _ V0). unfold update.
     pose proof (ordinary m2 f fs 8 (Scratch.fresh a (widened n*32)) (proj1 V0) (proj1 (proj2 V0)) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as H1.
     eapply (trans _ _ _ _ _ H1);apply ordinary;[exact (proj1 H1)|exact (proj1 (proj2 H1))|lia|lia|lia|lia].
Qed.


Lemma slot fs a i n : storage fs a (n*32)->i<n ->storage fs (plus a (i*32)) 32.
Proof.
 intros [A E] H. pose proof (Buffer.offset _ _ (i*32) A ltac:(lia)).
 unfold Buffer.area in A. split;[unfold Buffer.area;lia|].
 intros f I w G. specialize (E f I w G). unfold Buffer.within in *. lia.
Qed.
Lemma after m f fs i n m1 : layout m f fs i n->chain m f fs->ready m->
 effect m f i n m1->kept_frame m m1 f fs.
Proof.
 intros A C R (m2&j&D&(m3&K&L&->)).
 destruct (prepare _ _ _ _ _ _ _ A C R D) as (H&B&T&V0).
 pose proof (protect m2 m3 _ _ _ (proj2 (slot _ _ _ _ T H)) L) as Y.
 assert (W0:kept_frame m2 m3 f fs).
 { apply guarded;[exact (proj1 V0)|exact (proj1 (proj2 V0))| |exact Y].
   unfold same_key,FrameFields.ptr. rewrite K;auto. }
 eapply (trans _ _ _ _ _ V0). eapply (trans _ _ _ _ _ W0).
 apply ordinary;[exact (proj1 W0)|exact (proj1 (proj2 W0))|lia|lia|lia|lia].
Qed.
Definition discipline Q :=
 forall m f fs,chain m f fs->Q m (f::fs)->ready m->
 exists i n,layout m f fs i n /\ (forall m1,effect m f i n m1->Q m1 (f::fs)).
Theorem ok Q : discipline Q->
 (forall s f fs i n vs r t,proper s->chain (image s) f fs->ready (image s)->
  layout (image s) f fs i n->from s stack_push vs r t->relevant r->success (image s) f i n r (image t))->
 BasicGas.push_ok Q.
Proof.
 intros D E vs s k r t P (f&fs&C&G&->) R F. apply Trap.required. intro H.
 destruct (D _ _ _ C G R) as (i&n&A&B).
 destruct (E s f fs i n vs r t P C R A F H) as [(v&->&Y)|(v&->&Y)].
 - intros _. rewrite Y. exists (total (image s) (f::fs));split.
   + exists f,fs;auto.
   + rewrite (FrameFields.awake _ R);lia.
 - destruct (after _ _ _ _ _ _ A C R Y) as [U [V0 J0]].
   exists (total (image t) (f::fs));split.
   + exists f,fs;auto.
   + split;[lia|assumption].
Qed.
