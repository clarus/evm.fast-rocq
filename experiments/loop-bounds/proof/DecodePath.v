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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields Leaves.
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
Import Leaves.

Definition owner := routine guestFn__decode_step.
Definition path := match owner with Dec _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>Skip end.
Lemma form :owner=begin (strlit "rlp_decode_fully") path.
Proof. reflexivity. Qed.
Definition case_of p := forall s a b c v t,proper s->pool s->has pos a s->has lenkey b s->has array c s->
 run p s (Some (panSem.Return v)) t->decoded s v t.
Lemma step e p q : exits p=true->case_of p->case_of q->case_of (Seq (If e p Skip) q).
Proof.
 intros M H I s a b c v t C P A B K E. destruct (Terminal.either _ _ _ _ _ _ C M E) as [G|G];
 [exact (H s a b c _ _ C P A B K G)|exact (I s a b c _ _ C P A B K G)].
Qed.
Lemma protect e args p :case_of p->case_of (Seq (If e (fault args) Skip) p).
Proof.
 intros M s a b c v t C P A B K E. exact (M s a b c _ _ C P A B K
  (Terminal.guard s _ args _ (Some (panSem.Return v)) _ C Logic.I E)).
Qed.
Lemma item args p :case_of p->case_of (DecCall (strlit "pi") Quartet.four (strlit "rlp_item") args p).
Proof.
 intros M s a b c v t C P A B K E.
 destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&y&u&h&F&G&Y&J&->).
 pose proof (Partition.read (strlit "rlp_item") vs s y u eq_refl C P G) as T.
 set (g:=Meter.later s (strlit "pi") y u) in *.
 exact (before s g _ h T (M g a b c v h (from_end s _ _ _ _ C G) (proj1 T)
  (CellVars.later s u (strlit "pi") pos _ _ ltac:(discriminate) A)
  (CellVars.later s u (strlit "pi") lenkey _ _ ltac:(discriminate) B)
  (CellVars.later s u (strlit "pi") array _ _ ltac:(discriminate) K) J)).
Qed.
Lemma compact args e args1 e1 args2 args3 e2 args4 :
 case_of (DecCall cn (Comb [One;One;One]) (strlit "compact_to_nibbles") args
  (Seq (If e (leaf args1 e1 args2 args3) Skip) (Seq (If e2 (fault args4) Skip) linear))).
Proof.
 intros s a b c v t C P A B K E.
 destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&y&u&h&F&G&Y&J&->).
 pose proof (Uncompact.compact _ _ _ _ C P G) as T. destruct (PackFields.shape _ Y) as (d&w&x&->).
 set (g:=Meter.later s cn (trio d w x) u) in *.
 assert (D:proper g) by exact (from_end s _ _ _ _ C G).
 assert (A0:has pos a g) by (apply FrameFields.other;[discriminate|exact A]).
 assert (B0:has lenkey b g) by (apply FrameFields.other;[discriminate|exact B]).
 assert (K0:has array c g) by (apply FrameFields.other;[discriminate|exact K]).
 apply (before s g v h T).
 destruct (Terminal.either g e (leaf args1 e1 args2 args3) _ _ _ D eq_refl J) as [Z|Z].
 - exact (on_value g _ _ _ _ _ _ _ _ D (proj1 T) A0 B0 Z).
 - exact (line_ok g c a b d w x _ _ D (proj1 T) K0 A0 B0 (CellVars.put _ _ _)
   (Terminal.guard g _ _ _ (Some (panSem.Return v)) _ D Logic.I Z)).
Qed.
Lemma sliced args e p s a b v t :case_of p->proper s->pool s->has pos a s->has lenkey b s->
 run (DecCall (strlit "sl") (Comb [One;One]) (strlit "rlp_list_to_slices") args
      (Dec array One e p)) s (Some (panSem.Return v)) t->decoded s v t.
Proof.
 intros M C P A B E. destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&y&u&h&F&G&Y&J&->).
 pose proof (Slices.slices _ _ _ _ C P G) as T.
 destruct (Unpack.scope _ _ _ _ _ _ _ J) as ([[c]| | ]&d&_&Z&H&->);try discriminate Z.
 set (g:=set_var array (ValWord c) (Meter.later s (strlit "sl") y u)) in *.
 refine (before s g v d T (M g a b c _ _ (from_end s _ _ _ _ C G) (proj1 T) _ _ (WordData.local _ _ _) H));
 repeat (apply FrameFields.other;[discriminate|]);assumption.
Qed.
Lemma empty e args s v t : proper s->pool s->
 run (Seq (If e (panLang.Return (panLang.RStruct [lit 0;lit 0])) Skip) (fault args))
 s (Some (panSem.Return v)) t->decoded s v t.
Proof.
 intros C P E. destruct (Terminal.either _ _ (panLang.Return (panLang.RStruct [lit 0;lit 0])) _ _ _ C eq_refl E) as [B|B].
 - destruct (Unpack.leave _ _ _ _ B) as (w&H&Y&->). injection Y as <-.
   left;exists (W 0). split;[injection H as <-;reflexivity|split;[unfold fits,line,HeapRoom.high;rewrite natural;lia|exact (Partition.id s P)]].
 - exfalso;exact (failed _ _ _ _ C B Logic.I).
Qed.
Theorem paths s a b v t : proper s->pool s->has pos a s->has lenkey b s->
 run path s (Some (panSem.Return v)) t ->decoded s v t.
Proof.
 intros C P A B E. cbn [path owner routine guestFn__decode_step panLang.body] in E.
 match type of E with run (Seq (If _ ?p Skip) _) _ _ _ =>
 destruct (Terminal.either s _ p _ _ _ C eq_refl E) as [H|H] end.
 - exact (empty _ _ _ _ _ C P H).
 - refine (sliced _ _ _ s a b _ _ _ C P A B H).
   apply step;[reflexivity|apply item,protect,compact|apply protect;exact (on_branch)].
Qed.

Lemma code__decode_step : FLOOKUP installed (strlit "_decode_step")=binding guestFn__decode_step.
Proof. exact (eq_refl (binding guestFn__decode_step) <: FLOOKUP installed (strlit "_decode_step")=binding guestFn__decode_step). Qed.
Lemma transfer s v h t :image t=image h->decoded s v h->decoded s v t.
Proof.
 intros M [(a&->&X&H)|(a&->&R)].
 - left;exists a;split;[reflexivity|split;[exact X|exact (Parsing.after_image _ _ _ (eq_sym M) H)]].
 - right;exists a;split;[reflexivity|intro K]. injection M as L B.
   destruct (R K) as [[P [A [Y [H E]]]] T].
   split;[|rewrite B;exact T]. unfold Fence.scratch,cursor;rewrite L,B.
   split;[exact (same_pool h t L P)|split;[exact A|auto]].
Qed.
Theorem decode s vs v t : proper s->pool s->
 from s (strlit "_decode_step") vs (Some (panSem.Return v)) t->decoded s v t.
Proof.
 intros C P (p&l&ret0&L&E&_).
 unfold lookup_code in L;rewrite code__decode_step in L. cbn [binding guestFn__decode_step] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p.
 change (run owner (Meter.entry s l) (Some (panSem.Return v)) t) in E. rewrite form in E.
 destruct (entering _ _ (Meter.entry s l) _ _ Parsing.full eq_refl C P E) as (u&h&a&b&D&T&A&B&G&H).
 exact (transfer s v h t H (before s u v h T (paths u a b _ _ D (proj1 T) A B G))).
Qed.
