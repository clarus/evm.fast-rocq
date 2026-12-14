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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields Leaves DecodePath DecodeCredit DecodePush Columns.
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

Import Columns.

Definition rid := strlit "r".
Definition field i := RField i (ref rid).
Definition first := Seq (put top 80 (lit 0))
 (Seq (Assign Local answer (field 1)) (Assign Local mode (lit 0))).
Definition more := Seq (put top 80 (field 3))
 (Seq (Assign Local (strlit "cur_p") (field 1))
 (Seq (Assign Local (strlit "cur_n") (field 2)) (Assign Local mode (lit 1)))).
Definition path := If (FrameCode.eq0 (field 0)) first more.
Definition call e args := Dec array One e (DecCall rid Quartet.four (strlit "_resolve_step") args path).
Lemma update s t a height e w :mapped a->pile s a height->proper s->pool s->has top a s->
 gives s e w->run (put top 80 e) s None t->pool t /\ locals t=locals s /\ same s t /\ pile t a height.
Proof.
 intros M I C P A X E. destruct (change s t a w 80 e M C P ltac:(lia) A X E) as (Q&L&O&G&U).
 destruct (extract _ _ _ I M) as (b&h&k&B&H&->).
 destruct (hold _ _ _ _ _ O B) as [_ [Z [R T]]].
 split;[exact Q|split;[exact L|split;[exact (proj1 O)|]]].
 split;[eapply next;[lia|exact M|exact R|eapply copied;[|exact H]|exact T]|auto].
 intros i K. apply G;lia.
Qed.
Lemma on_path s t a height x b c d bound :mapped a->pile s a height->proper s->pool s->has top a s->
 CellVars.data s rid (Quartet.assemble x b c d)->(x=W 0->fits b 32)->credit s height 2=bound->
 run path s None t->paid bound t.
Proof.
 intros M I C P A X F <- E.
 assert (U:gives s (field 0) x /\ gives s (field 3) d).
 { unfold gives,field,ref;cbn [eval];rewrite X;split;reflexivity. }
 destruct (FrameFields.equal_case _ _ _ _ _ _ E) as [[Y B]|(w&_&_&B)].
 - assert (D:x=W 0) by (destruct U as [G _];unfold gives in G,Y;rewrite G in Y;injection Y as D;exact D).
   destruct (LowerWrite.after _ _ _ _ _ B eq_refl Logic.I) as (h&G&J).
   destruct (update s h _ _ _ _ M I C P A (lit_ok s 0) G) as (Q&L&S&T).
   refine (choose h a height b _ (field 1) t Q T (CellVars.read_set s h _ _ A L) _ (F D) _ J).
   + unfold gives,field,ref;cbn [eval];rewrite L,X;reflexivity.
   + rewrite (coins s h _ _ S);unfold credit;lia.
 - destruct (LowerWrite.after _ _ _ _ _ B eq_refl Logic.I) as (h&G&J).
   destruct (update s h _ _ _ _ M I C P A (proj2 U) G) as (Q&L&S&T).
   destruct (LowerWrite.after _ _ _ _ _ J eq_refl Logic.I) as (u&G0&J0).
   destruct (LowerWrite.after _ _ _ _ _ J0 eq_refl Logic.I) as (g&G1&J1).
   destruct (Unpack.setting _ _ _ _ _ G0) as (v0&_&_&->).
   destruct (Unpack.setting _ _ _ _ _ G1) as (v1&_&_&->).
   destruct (LoopCases.set _ _ _ _ _ _ (lit_ok _ 1) J1) as [_ ->].
   right;exists a,height,1;split;[split;[exact Q|split;[exact T|split]]|].
   + do 3 (apply FrameFields.other;[discriminate|]);exact (CellVars.read_set s h _ _ A L).
   + split;[apply WordData.local|right;left;reflexivity].
   + change (credit h height 1<credit s height 2). rewrite (coins s h _ _ S);unfold credit;lia.
Qed.
Theorem two s t a height e args :proper s->pool s->pile s a height->has top a s->mapped a->
 run (call e args) s None t->paid (credit s height 2) t.
Proof.
 intros C P L A M E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&F&->).
 set (g:=set_var array v s) in *.
 destruct (BorrowWrite.after _ _ _ _ _ g _ C F) as (y&h&j&(vs&_&B)&Y&H&->).
 destruct (Quartet.quad _ Y) as (x&b&c&d&->).
 destruct (ResolveStep.resolve g _ _ _ C P B) as [T I].
 set (m0:=Meter.later g rid (Quartet.assemble x b c d) h) in *.
 do 2 restore_ok.
 refine (on_path m0 j a height x b c d _ M (move g m0 a height T L)
 (from_end g _ _ _ _ C B) (proj1 T) _ (CellVars.put _ _ _) (I _ _ _ _ eq_refl) _ H).
 - apply (CellVars.later g h rid top);[discriminate|apply FrameFields.other;[discriminate|exact A]].
 - exact (coins s m0 height 2 (proj1 (proj2 T))).
Qed.
