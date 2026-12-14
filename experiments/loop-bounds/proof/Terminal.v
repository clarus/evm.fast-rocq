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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode.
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

Definition fault args := FrameCode.issue (strlit "mpt_fail") args.
Lemma failed s args r t : proper s->run (fault args) s r t->viable r->False.
Proof.
 intros C E H. destruct (Unpack.direct (Some None) _ _ _ _ _ C E)
   as (u&z&(vs&A&(p&l&ret0&L&G&_))&[(v&->&K)|(X&->&_)]).
 - unfold lookup_code in L;rewrite code_mpt_fail in L.
   cbn [binding guestFn_mpt_fail] in L.
   destruct (_ && _)%bool;[|discriminate L].
   injection L as J Y V0;subst p. cbn [routine guestFn_mpt_fail panLang.body] in G.
   destruct (Unpack.separate _ _ _ _ _ G) as [[W Y0]|(h&Y0&_)];
   exact (HeapFlow.raise _ _ _ _ _ (proj1 Y0) Logic.I).
 - destruct z as [[]|];contradiction.
Qed.
Fixpoint exits p := match p with
 | panLang.Return _ |Raise _ _=>true
 | Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>exits q
 | If _ p q=>(exits p && exits q)%bool
 | Call (Some (None,None)) f _=>bool_decide (f=strlit "mpt_fail")
 | _=>false end.
Lemma no p : exits p=true->forall s t,proper s->run p s None t->False.
Proof.
 revert p. fix IH 1.
 intros p B s t C E.
 destruct p as [|key sh e q| | | | | |l q|e l q| | | |k f xs|key sh f xs q| | | | | | |];
 cbn [exits] in B;try discriminate B.
 - destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&A&->). exact (IH _ B (set_var key v s) _ C A).
 - destruct (Unpack.separate _ _ _ _ _ E) as [[W _]|(u&G&J)];
   [contradiction|exact (IH _ B _ _ (outcome_ok _ _ _ _ C G) J)].
 - destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&W&H). apply Bool.andb_true_iff in B as [L R].
   destruct (negb _);[exact (IH _ L _ _ C H)|exact (IH _ R _ _ C H)].
 - destruct k as [[[v0|] [h|]]|];try discriminate B. apply bool_decide_spec in B. subst f.
   exact (failed _ _ _ _ C E Logic.I).
 - destruct (BorrowWrite.after _ _ _ _ _ _ _ C E) as (v&u&h&(vs&_&A)&_&H&->).
   exact (IH _ B (Meter.later s key v u) _ (from_end _ _ _ _ _ C A) H).
 - exact (HeapFlow.raise _ _ _ _ _ (proj1 E) Logic.I).
 - destruct (Unpack.leave _ _ _ _ E) as (v&_&Y&_);discriminate Y.
Qed.
Lemma either s e p q r t : proper s->exits p=true->
 run (Seq (If e p Skip) q) s r t->run p s r t \/ run q s r t.
Proof.
 intros C H E. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&G)];
 destruct (FrameFields.fork _ _ _ _ _ _ Y) as (w&W0&K);destruct (negb _).
 - left;assumption.
 - contradiction (W (proj1 (LoopCases.skip _ _ _ K))).
 - exfalso;exact (no _ H _ _ C K).
 - destruct (LoopCases.skip _ _ _ K) as [_ ->];right;assumption.
Qed.
Lemma guard s e args q r t : proper s->viable r->
 run (Seq (If e (fault args) Skip) q) s r t ->run q s r t.
Proof.
 intros C H E. destruct (either _ _ (fault args) _ _ _ C eq_refl E) as [A|A];
 [exfalso;exact (failed _ _ _ _ C A H)|assumption].
Qed.
Lemma returned key sh f args p s v t : proper s->run (DecCall key sh f args p) s (Some (panSem.Return v)) t ->
 exists vs (y:panSem.v 64) u h,OPT_MMAP (eval s) args=Some vs /\ from s f vs (Some (panSem.Return y)) u /\ shape_of y=sh /\
 run p (Meter.later s key y u) (Some (panSem.Return v)) h /\ t=restore key s h.
Proof.
 intros C E. destruct (binding_run _ _ _ _ _ _ _ _ C E)
   as (u&z&(vs&F&A)&[(x&h&->&Y&B&->)|(X&J&_)]).
 - exists vs,x,u,h;auto.
 - subst z;contradiction.
Qed.
