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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple HeapRoom ScratchArena HeaderReturn LastDigit .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandCode CapacityStep CapacityRaise Expansion .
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

Import asm panLang WordData FrameFields FrameCall PaintCode PaintLoop.
Implicit Types (base:word 64) (width len i j k n:N).
Import CopySlice.
Import CopySlice FrameFields WordData.
Implicit Types (fn:funname) (key:varname) (e:exp 64).
Import SafeCall.
Import FrameCode FrameStore FrameFields FrameChain FrameCall WordData.
Implicit Types (m:World) (f:Pair) (fs:list Pair) (roof:word 64).
Import FrameSpace FrameChain FrameFields FrameStore.
Implicit Types (Q:World->list Pair->Prop).
Import MemoryLayout.
Implicit Types (amount expr arg:exp 64).
Import ExpandCode.
Import CapacityStep ExpandCode.
Import CapacityRaise.
Import Expansion.

Definition outcome m f base roof i n k m1 :=(k=0 /\ m1=m) \/ Expansion.result m f base roof i n k m1.
Lemma body s t f fs base roof i n k v:proper s->chain (image s) f fs->ready (image s)->
 layout (image s) f fs base roof i n->k<2^64->has ExpandCode.add (W k) s->
 run ExpandCode.body s (Some (panSem.Return v)) t->outcome (image s) f base roof i n k (image t).
Proof.
 intros C P R L K A E.
 pose proof (WordData.eq_n s _ _ _ _ (var _ _ _ A) (lit_ok s 0) K ltac:(lia)) as X.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W0 F]|(u&F&J)];
 pose proof (Unpack.choice _ _ _ _ _ _ _ X F) as Y;destruct (k=?0) eqn:B.
 - apply N.eqb_eq in B. destruct (Unpack.leave _ _ _ _ Y) as (w&_&_&->). left;split;[exact B|reflexivity].
 - contradiction (W0 (proj1 (LoopCases.skip _ _ _ Y))).
 - destruct (Unpack.leave _ _ _ _ Y) as (w&_&U&_);discriminate U.
 - destruct (LoopCases.skip _ _ _ Y) as [_ ->];right.
   destruct (Unpack.scope _ _ _ _ _ _ _ J) as (v1&h1&B1&_&J1&->).
   pose proof (FrameStore.scalar s ev 32 (exec f) _ (proj1 (proj1 P)) B1) as Z1.
   rewrite (used _ _ _ _ _ _ _ L) in Z1;subst v1.
   set (s1:=set_var lenkey (V (W i)) s) in *.
   destruct (Unpack.scope _ _ _ _ _ _ _ J1) as (v2&h2&B2&_&J2&->).
   pose proof (FrameStore.scalar s1 ev 40 (exec f) _ (proj1 (proj1 P)) B2) as Z2.
   change (v2=V (read (image s) (exec f) 40)) in Z2.
   rewrite (capacity _ _ _ _ _ _ _ L) in Z2;subst v2.
   set (s2:=set_var cap (V (W n)) s1) in *.
   assert (I2:has lenkey (W i) s2) by (apply FrameFields.other;[discriminate|apply WordData.local]).
   assert (K2:has ExpandCode.add (W k) s2) by (do 2 (apply FrameFields.other;[discriminate|]);exact A).
   pose proof (add_n _ _ _ _ _ (var _ _ _ I2) (var _ _ _ K2)) as D.
   destruct (LoopCases.scope _ _ _ _ _ _ _ _ D J2) as (h3&J3&->).
   set (s3:=set_var nlen (V (W (i+k))) s2) in *.
   refine (Expansion.work s3 h3 _ _ _ _ _ _ _ _ C P R L K _ _ (WordData.local _ _ _) _ J3).
   + apply FrameFields.other;[discriminate|assumption].
   + apply FrameFields.other;[discriminate|assumption].
   + apply FrameFields.other;[discriminate|apply WordData.local].
Qed.
Theorem effect s vs v t f fs base roof i n :proper s->chain (image s) f fs->ready (image s)->
 layout (image s) f fs base roof i n->
 from s expand vs (Some (panSem.Return v)) t->
 exists k,vs=[V (W k)] /\ k<2^64 /\ outcome (image s) f base roof i n k (image t).
Proof.
 intros P C R H (p&loc&ret&A&F&_). unfold lookup_code,expand in A;rewrite code_extend_memory in A.
 cbn [Witness.binding guestFn_extend_memory] in A.
 destruct (_ && _)%bool eqn:B in A;[|discriminate A].
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M. cbn [params] in M.
 destruct vs as [|[[w]| |] [|v0 vs]];repeat match goal with
 | L:list.LIST_REL _ (_::_) _ |- _ => inversion L;clear L;subst end;
 try solve [discriminate|inversion M|match goal with H0:list.LIST_REL _ [] (_::_) |- _=>inversion H0 end].
 injection A as V1 U Z;subst p loc ret.
 match type of F with run _ ?s0 _ _=>set (m0:=s0) in * end.
 exists (w2n w);split;[rewrite id_n;reflexivity|split;[apply word_span|]].
 refine (body m0 t f fs base roof i n _ _ P C R H (word_span w) _ F).
 rewrite id_n;reflexivity.
Qed.
Lemma after m m1 f fs base roof i n k:chain m f fs->ready m->layout m f fs base roof i n->
 outcome m f base roof i n k m1->PushWorld.kept_frame m m1 f fs.
Proof.
 intros C R L [[_ ->]|H];[unfold PushWorld.kept_frame;auto|exact (Expansion.unchanged _ _ _ _ _ _ _ _ _ C R L H)].
Qed.
