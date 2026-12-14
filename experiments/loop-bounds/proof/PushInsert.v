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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushMove PushAlloc PushGrow.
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

Lemma address s f i r t : ptr (image s) ev (exec f)->has sp (W i) s->
 run (Store pos (ref valname)) s r t ->gives s pos (plus (stack (image s) f) (i*32)).
Proof.
 intros P S [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s pos) as [v|] eqn:K;[|reject E].
 destruct (FrameStore.sum _ _ _ _ K) as (x&y&X&_&_).
 pose proof (FrameStore.scalar s _ _ (exec f) _ P X) as L. unfold V in L;injection L as ->.
 apply WordData.add;[exact X|exact (LastDigit.mul _ _ _ 32 (var _ _ _ S))].
Qed.
Lemma store s f i v r t : ptr (image s) ev (exec f)->own s i v->shape_of v=Quartet.four->
 Buffer.area (plus (stack (image s) f) (i*32)) 32->
 run (Store pos (ref valname)) s r t->r=None /\ locals t=locals s /\ globals t=globals s /\
 Buffer.limited (plus (stack (image s) f) (i*32)) 32 (memory s) (memory t).
Proof.
 intros P [S H] V0 A E. pose proof (address _ _ _ _ _ P S E) as L.
 destruct (Quartet.quad _ V0) as (x&y&c&d&->).
 destruct (StoreFour.wrote _ _ _ _ _ _ _ _ _ _ L H E) as [-> [-> _]].
 split;[reflexivity|split;[reflexivity|split;[reflexivity|exact (StoreFour.footprint _ _ _ _ _ _ A)]]].
Qed.
Lemma pushed s f i v r t : ptr (image s) ev (exec f)->own s i v->shape_of v=Quartet.four->
 Buffer.area (plus (stack (image s) f) (i*32)) 32->
 run insert s r t->(exists val,r=Some (panSem.Return val)) /\ inserted (image s) f i (image t).
Proof.
 intros P S V0 A E. destruct (LoopCases.seq _ _ _ _ _ (fun z u D=>proj1 (store _ _ _ _ _ _ P S V0 A D)) E) as (u&B&D).
 destruct (store _ _ _ _ _ _ P S V0 A B) as [_ [L [M H]]].
 assert (K:ptr (image u) ev (exec f)) by (unfold FrameFields.ptr;cbn [image FrameFields.reg];rewrite M;exact P).
 pose proof (proj1 (transfer _ _ _ _ L S)) as X.
 destruct (FrameStore.saved _ _ _ _ _ _ _ _ _ K (add_n _ _ _ _ _ (var _ _ _ X) (lit_ok u 1)) D) as (h&Y&_&F).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok h 0) F) as [-> ->]. split;[eexists;reflexivity|].
 exists (image u);split;[exact M|split;[exact H|exact Y]].
Qed.
Lemma tail_effect s f fs i j v r t : chain (image s) f fs->own s i v->shape_of v=Quartet.four->
 i<j->j<=1024->storage (f::fs) (stack (image s) f) (j*32)->
 run PushCode.tail s r t->(exists val,r=Some (panSem.Return val)) /\ inserted (image s) f i (image t).
Proof.
 intros C S V0 A B H E.
 pose proof (eq_n s _ _ i 1024 (var _ _ _ (proj1 S)) (lit_ok s 1024) ltac:(lia) ltac:(lia)) as K.
 rewrite (proj2 (N.eqb_neq i 1024) ltac:(lia)) in K.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)];
 destruct (LoopCases.skip _ _ _ (Unpack.choice _ _ _ _ _ _ _ K Y)) as [Z ->];[contradiction|].
 exact (pushed _ _ _ _ _ _ (proj1 (proj1 C)) S V0 (proj1 (slot _ _ _ _ H A)) F).
Qed.
