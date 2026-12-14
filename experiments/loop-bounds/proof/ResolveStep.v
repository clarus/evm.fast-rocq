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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing.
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

Definition owner := routine guestFn__resolve_step.
Definition path := match owner with Dec _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>Skip end.
Lemma shape :owner=begin (strlit "rlp_item") path.
Proof. reflexivity. Qed.
Definition yields v := forall x a b c,v=Quartet.assemble x a b c ->x=W 0 ->fits a 32.
Definition accepts p := forall s v t,proper s->pool s->run p s (Some (panSem.Return v)) t ->
 stable s t /\ yields v.
Lemma one (e1 e2 e3:exp 64) : accepts (panLang.Return (panLang.RStruct [lit 1;e1;e2;e3])).
Proof.
 intros s v t C P E. destruct (Unpack.leave _ _ _ _ E) as (w&F&Y&->). injection Y as <-.
 split;[exact (Partition.id s P)|].
 intros x a b c G H. subst v x. cbn [eval OPT_MMAP lit] in F.
 destruct (eval s e1);[|discriminate F]. destruct (eval s e2);[|discriminate F]. destruct (eval s e3);discriminate F.
Qed.
Lemma zero : accepts (panLang.Return (panLang.RStruct [lit 0;lit 0;lit 0;lit 0])).
Proof.
 intros s v t C P E. destruct (LoopCases.ret (panLang.RStruct [lit 0;lit 0;lit 0;lit 0]) s _ _ (Quartet.assemble (W 0) (W 0) (W 0) (W 0)) (eq_refl
   (Some (Quartet.assemble (W 0) (W 0) (W 0) (W 0)))) E) as [Y ->].
 injection Y as ->. split;[exact (Partition.id s P)|].
 intros x a b c G H. injection G as _ <- _ _. unfold fits,line,HeapRoom.high.
 change (0+32<=2952790016);lia.
Qed.
Lemma hash key args : accepts (DecCall key One (strlit "node_new_hashed") args
 (panLang.Return (panLang.RStruct [lit 0;ref key;lit 0;lit 0]))).
Proof.
 intros s v t C P E. destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&y&u&h&_&B&Y&H&->).
 destruct (NewNode.hash _ _ _ _ C P B) as (a&->&[K _]&M).
 destruct (Unpack.leave _ _ _ _ H) as (z&F&J&->). injection J as <-.
 split;[exact M|]. intros x b c d G R0. subst v x.
 cbn [eval OPT_MMAP lit ref Meter.later set_var set_locals locals] in F.
 rewrite FLOOKUP_UPDATE in F. destruct (decide _);[|congruence]. injection F as <-. exact K.
Qed.
Lemma either e p q : exits p=true->accepts p->accepts q ->accepts (Seq (If e p Skip) q).
Proof.
 intros A B M s v t C P E.
 destruct (Terminal.either _ _ _ _ _ _ C A E) as [H|H];[exact (B _ _ _ C P H)|exact (M _ _ _ C P H)].
Qed.
Lemma guard e args q : accepts q ->accepts (Seq (If e (fault args) Skip) q).
Proof.
 intros M s v t C P E. exact (M _ _ _ C P (Terminal.guard s e args q (Some (panSem.Return v)) t C Logic.I E)).
Qed.
Lemma lookup key sh args p : accepts p->accepts (DecCall key sh (strlit "nodedb_lookup") args p).
Proof.
 intros M s v t C P E. destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&y&u&h&_&B&Y&H&->).
 pose proof (Partition.read (strlit "nodedb_lookup") vs s y u eq_refl C P B) as T.
 set (g:=Meter.later s key y u).
 destruct (M g v h (from_end _ _ _ _ _ C B) (proj1 T) H) as [R A].
 exact (conj (Partition.chain s g h T R) A).
Qed.
Theorem paths : accepts path.
Proof.
 cbn [path owner routine guestFn__resolve_step panLang.body].
 apply either;[reflexivity| |apply one].
 apply either;[reflexivity|apply zero|]. apply guard,lookup,either;[reflexivity|apply hash|apply one].
Qed.
Theorem resolve s vs v t : proper s->pool s->
 from s (strlit "_resolve_step") vs (Some (panSem.Return v)) t ->
 stable s t /\ yields v.
Proof.
 intros C P (p&l&ret0&L&E&_).
 unfold lookup_code in L;rewrite code__resolve_step in L. cbn [binding guestFn__resolve_step] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p.
 change (run owner (Meter.entry s l) (Some (panSem.Return v)) t) in E. rewrite shape in E.
 destruct (entering _ _ (Meter.entry s l) _ _ Parsing.item eq_refl C P E) as (u&h&a&b&D&T&_&_&G&H).
 destruct (paths _ _ _ D (proj1 T) G) as [U M].
 exact (conj (Parsing.after_image s h t (eq_sym H) (Partition.chain s u h T U)) M).
Qed.
