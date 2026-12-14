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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition.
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

Definition scratch k s a t :=
 pool t /\ cursor t a /\ line<=w2n a /\
 (exists b,cursor s b /\ w2n a+k<=w2n b) /\ forall w,old s w->memory t w=memory s w.
Lemma limit s a k v t : proper s->pool s->cursor s a->has Scratch.size (W k) s->
 run (routine guestFn_scratch_alloc) s (Some (panSem.Return v)) t ->line<=w2n (Scratch.fresh a k).
Proof.
 intros C P A K E. cbn [routine guestFn_scratch_alloc panLang.body] in E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (A:gives s (Var Global Spine.arena) a) E) as (u&B&->).
 set (g:=set_var Scratch.here (V a) s).
 pose proof (Trap.guarded _ _ _ g _ _ C B Logic.I) as M.
 pose proof (Scratch.positioned g a k (WordData.local _ _ _) (FrameFields.other s Scratch.here Scratch.size _ _
   ltac:(discriminate) K)) as Y.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ Y M) as (h&H&->).
 set (j:=set_var Scratch.after (V (Scratch.fresh a k)) g) in *.
 destruct (Unpack.separate _ _ _ _ _ H) as [[W L]|(d&L&J)].
 - contradiction (W (proj1 (Trap.pass _ _ j _ _ C L Logic.I))).
 - destruct (FrameFields.compared _ _ _ _ _ _ _ _ L) as (x&y&X&V0&G).
   pose proof (proj2 P y V0) as F. pose proof (WordData.var _ _ _ (WordData.local g Scratch.after (Scratch.fresh a k))) as A0.
   change (gives j (ref Scratch.after) x) in X. unfold gives in X,A0;fold j in A0. rewrite A0 in X. injection X as <-.
   cbn [word_cmp] in G;rewrite word_lo_w2n in G.
   destruct (w2n (Scratch.fresh a k) <? w2n y) eqn:T;[exfalso;exact (Trap.trapped j _ _ _ C G Logic.I)|].
   apply N.ltb_ge in T;lia.
Qed.
Lemma boundary s a k v t : proper s->pool s->cursor s a->
 from s SpineAlloc.alloc [V (W k)] (Some (panSem.Return v)) t->line<=w2n (Scratch.fresh a k).
Proof.
 intros C P A (p&l&ret0&L&E&_).
 unfold lookup_code,SpineAlloc.alloc in L;rewrite code_scratch_alloc in L.
 cbn [binding guestFn_scratch_alloc] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p l ret0.
 match type of E with run _ ?g _ _=>exact (limit g _ _ _ _ C P A eq_refl E) end.
Qed.
Lemma reserve s v t k : proper s->pool s->
 from s SpineAlloc.alloc [V (W k)] (Some (panSem.Return v)) t->
 exists b,v=V b /\ cursor t b /\ line<=w2n b /\ pool t /\ memory t=memory s /\
 (mapped b->pitch k->scratch k s b t).
Proof.
 intros C P E. destruct (BorrowPush.reserved _ _ _ _ C E) as (a&b&A&->&->&B&K&M).
 pose proof (boundary _ _ _ _ _ C P A E) as U.
 assert (Q:pool t).
 { destruct P as [(w&H&X&Y) F]. split.
   - exists w;split;[exact (eq_trans (K HeapRoom.hp ltac:(discriminate)) H)|auto].
   - intros y V0. apply F. exact (eq_trans (eq_sym (K frame ltac:(discriminate))) V0). }
 exists (Scratch.fresh a k). split;[reflexivity|split;[exact B|split;[exact U|split;[exact Q|split;[exact M|]]]]].
 intros L N. split;[exact Q|split;[exact B|split;[exact U|split;[exists a;split;[exact A|apply SpineAlloc.below;assumption]|]]]].
 intros;rewrite M;reflexivity.
Qed.
