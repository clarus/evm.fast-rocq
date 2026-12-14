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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice HeaderReturn HeapRoom HeapAddress LastDigit.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop.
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

Lemma code_scratch_release : FLOOKUP installed (strlit "scratch_release")=binding guestFn_scratch_release.
Proof. exact (eq_refl (binding guestFn_scratch_release) <: FLOOKUP installed (strlit "scratch_release")=binding guestFn_scratch_release). Qed.
Definition mark := strlit "mark".
Definition release := FrameCode.issue (strlit "scratch_release") [ref mark].
Definition handler := Seq release (Raise (strlit "RlpErr") (ref (strlit "e"))).
Definition check := Call (Some (None,Some (strlit "RlpErr",(strlit "e",handler)))) BorrowLoop.name
 [ref (strlit "p");ref (strlit "len")].
Lemma save s v t : from s (strlit "scratch_mark") [] (Some (panSem.Return v)) t ->
 shape_of v=One -> image t=image s /\ exists a,v=V a /\ cursor s a.
Proof.
 intros (p&l&ret0&L&E&_) Y. unfold lookup_code in L. rewrite code_scratch_mark in L.
 cbn [binding guestFn_scratch_mark] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J X U;subst p.
 cbn [routine guestFn_scratch_mark panLang.body] in E.
 destruct (Unpack.leave _ _ _ _ E) as (w&F&K&->). injection K as <-.
 destruct v as [[a]| | ];try discriminate Y. split;[reflexivity|exists a;split;[reflexivity|exact F]].
Qed.
Lemma returned s r t : proper s->run check s r t->viable r ->
 r=None /\ lower (image s) (image t) /\ locals t=locals s.
Proof.
 intros C [E H] R. unfold check in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|reject E]. rewrite (proj1 C) in E.
 destruct (lookup_code _ _ _) as [[p [l ret0]]|] eqn:B;[|reject E].
 destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s l) in E. destruct (evaluate (p,Meter.entry s l)) as [[[| | | |v|id v| ]|] u] eqn:G;
 try solve [reject E|injection E as U T;subst;contradiction].
 - destruct (negb _);[reject E|]. injection E as <- <-.
   split;[reflexivity|split;[exact (BorrowLoop.checked _ _ _ _ B (Meter.entry s l) _ _ C G)|reflexivity]].
 - destruct (bool_decide _);[|injection E as U T;subst;contradiction]. destruct (FLOOKUP _ _);[|reject E].
   destruct (_ && _)%bool;[|reject E].
   exfalso. exact (HeapTest.ending handler eq_refl _ _ _ E R).
Qed.
Lemma release_ok s a t : proper s->has mark a s->run release s None t ->
 cursor t a /\ kept (image s) (image t) /\ memory t=memory s.
Proof.
 intros C A E. destruct (FrameCall.regular _ _ _ _ C E) as (vs&u&B&(v&p&l&ret0&L&J&_)&->).
 cbn [OPT_MMAP] in B. change (eval s (ref mark)=Some (V a)) in A. rewrite A in B;injection B as <-.
 unfold lookup_code in L;rewrite code_scratch_release in L.
 cbn [binding guestFn_scratch_release] in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as G U T;subst p l ret0. cbn [routine guestFn_scratch_release panLang.body] in J.
 match type of J with run (Seq (Assign _ ?key ?e) _) ?g _ _ =>
 assert (D:gives g e a) by reflexivity;
 destruct (LoopCases.seq _ _ _ _ _ (fun z t1 F=>proj1 (Scratch.place g _ _ key _ _ D F)) J)
   as (h&H&K);destruct (Scratch.place g _ _ key _ _ D H) as [_ ->] end.
 destruct (Unpack.leave _ _ _ _ K) as (w&_&_&->).
 split;[exact (ScratchArena.here_set s arena a)|split;[|reflexivity]].
 intros key X. cbn [image FrameFields.reg set_locals globals empty_locals set_global set_globals].
 rewrite FLOOKUP_UPDATE. destruct (decide _);[exfalso;apply X;unfold arena,Scratch.arena;congruence|reflexivity].
Qed.
