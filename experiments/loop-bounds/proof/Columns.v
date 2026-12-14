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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields Leaves DecodePath DecodeCredit DecodePush.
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
Import ArrayWalk.
Implicit Types (cost bound height:N).
Import DecodeStack.
Import PackRecord.
Import PackFields.

Import DecodeCredit.


Definition base s a b height :=
 mapped a /\ old s a /\ memory s a=Word b /\ trail (memory s) (w2n a+88) b height.
Definition node s a b d i height := base s a b height /\
 tag (memory s) a 2 /\ memory s (plus a 16)=Word d /\ fits d 176 /\ memory s (plus a 32)=Word (W i) /\ i<16.
Lemma extract s a cost : pile s a cost->mapped a->
 exists b height k,base s a b height /\ headroom (memory s) a k /\ cost=k+height.
Proof.
 intros P M. pose proof (old_top _ _ _ P M) as O. destruct P as [T I].
 inversion T;subst;[unfold mapped,lo in M;rewrite natural in M by lia;lia|].
 eexists _,_,_;split;[unfold base;split;[assumption|split;[assumption|split;eassumption]]|split;[eassumption|reflexivity]].
Qed.
Lemma node_pile s a b d i height :node s a b d i height->pile s a (3*(16-i)+height).
Proof.
 intros [[M [A [B T]]] [K [D [F [X I]]]]].
 split;[eapply next;[lia|exact M|exact B|apply branch with (b:=d);assumption|exact T]|auto].
Qed.
Definition outside s t a := same s t /\ (forall w,w2n a+88<=w2n w->memory t w=memory s w) /\ memory t a=memory s a.
Lemma hold s t a b height : outside s t a->base s a b height->base t a b height.
Proof.
 intros [X [E U]] [M [P [H L]]].
 split;[exact M|split;[exact (old_kept _ _ _ X P)|split;[congruence|]]].
 inversion L;subst;[constructor|]. eapply preserve;[exact L|right;assumption|intros w D;apply E;lia].
Qed.
Definition agree s t a i := memory t (plus a i)=memory s (plus a i).
Lemma keep s t a i : mapped a->old s a->i<88->stable s t->agree s t a i.
Proof. intros M A I [_ [_ E]]. apply E. apply (old_upper _ _ _ A). rewrite (DecodeStack.add _ _ M I);lia. Qed.
Lemma keep_base s t a b height :stable s t->base s a b height->base t a b height.
Proof.
 intros P B. apply (hold s t a b height);[|exact B].
 destruct P as [_ [X E]]. destruct B as [_ [O _]]. split;[exact X|split;[|exact (E _ O)]].
 intros w D;apply E;apply (old_upper _ _ _ O);lia.
Qed.
Lemma keep_node s t a b d i height :stable s t->node s a b d i height->node t a b d i height.
Proof.
 intros P [B [K [D [F [X I]]]]]. split;[exact (keep_base _ _ _ _ _ P B)|].
 destruct B as [M [A _]]. unfold tag in *. unfold agree in *.
 split;[rewrite (keep s t a 8 M A ltac:(lia) P);exact K|split;[rewrite (keep s t a 16 M A ltac:(lia) P);exact D|]].
 split;[exact F|split;[rewrite (keep s t a 32 M A ltac:(lia) P);exact X|exact I]].
Qed.
Lemma change s t a w i e : mapped a->proper s->pool s->0<i<88->has top a s->gives s e w->
 run (put top i e) s None t->
 pool t /\ locals t=locals s /\ outside s t a /\
 (forall j,j<88->i<>j->agree s t a j) /\ memory t (plus a i)=Word w.
Proof.
 intros M C P I A X E.
 destruct (SpineWrite.store top i e s a w _ t C A X E) as [_ [_ [L [D U]]]].
 destruct (BorrowWrite.field_saved top i s a _ _ _ 88 (proj2 I) ltac:(unfold mapped,Mapped.hi in M;lia) A X E)
 as [G [_ T]].
 split;[exact (same_pool _ _ G P)|split;[exact L|split;[split;[exact D|split]|split]]].
 - intros y Y;apply T;auto.
 - rewrite U;unfold UPDATE;destruct (decide _) as [H|];[|reflexivity].
   apply (f_equal (@w2n 64)) in H;rewrite (DecodeStack.add _ _ M (proj2 I)) in H;lia.
 - intros j J K. unfold agree. rewrite U;apply away;auto;lia.
 - rewrite U;apply at_slot.
Qed.
Lemma node_change s t a b d i height w j e :node s a b d i height->proper s->pool s->
 16<j<88->has top a s->gives s e w->run (put top j e) s None t->
 pool t /\ locals t=locals s /\ same s t /\
 (forall k,k<16->(if j=?32 then w=W k else i=k)->node t a b d k height).
Proof.
 intros [B [K [D [F [X I]]]]] C P J A Y E.
 destruct (change s t a w j e (proj1 B) C P ltac:(lia) A Y E) as (Q&L&O&G&U).
 split;[exact Q|split;[exact L|split;[exact (proj1 O)|]]].
 intros k H Z. split;[exact (hold _ _ _ _ _ O B)|].
 unfold tag. rewrite (G 8 ltac:(lia) ltac:(lia)),(G 16 ltac:(lia) ltac:(lia)).
 split;[exact K|split;[exact D|split;[exact F|split;[|exact H]]]].
 destruct (j=?32) eqn:R.
 - apply N.eqb_eq in R;subst j w;assumption.
 - apply N.eqb_neq in R;subst k. rewrite (G 32 ltac:(lia) R);exact X.
Qed.
