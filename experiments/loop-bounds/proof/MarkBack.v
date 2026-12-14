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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple HeapRoom ScratchArena .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall .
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
Implicit Types (f:funname) (key:varname) (e:exp 64).
Import SafeCall.

Lemma code_heap_mark : FLOOKUP installed (strlit "heap_mark")=binding guestFn_heap_mark.
Proof. exact (eq_refl (binding guestFn_heap_mark) <: FLOOKUP installed (strlit "heap_mark")=binding guestFn_heap_mark). Qed.
Lemma code_heap_release : FLOOKUP installed (strlit "heap_release")=binding guestFn_heap_release.
Proof. exact (eq_refl (binding guestFn_heap_release) <: FLOOKUP installed (strlit "heap_release")=binding guestFn_heap_release). Qed.
Definition mark:=strlit "mark".
Definition tmp:=strlit "tmp".
Definition save:=strlit "heap_mark".
Definition drop:=strlit "heap_release".
Definition release:=FrameCode.issue drop [ref mark].
Lemma saved s v t a:HeapExact.heap s a->from s save [] (Some (panSem.Return v)) t->
 v=V a /\ image t=image s.
Proof.
 intros M (p&l&ret0&L&E&_). unfold lookup_code,save in L;rewrite code_heap_mark in L.
 cbn [binding guestFn_heap_mark] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J X U;subst p.
 cbn [routine guestFn_heap_mark panLang.body] in E.
 match type of E with run _ ?g _ _ =>
 destruct (LoopCases.ret _ _ _ _ _ (M:gives g (Var Global HeapRoom.hp) a) E) as [K ->] end.
 injection K as ->;split;reflexivity.
Qed.
Lemma released s a t : proper s->has mark a s->run release s None t ->
 globals t=(globals s |+ (HeapRoom.hp,V a)) /\ memory t=memory s.
Proof.
 intros C A E. destruct (FrameCall.regular _ _ _ _ C E) as (vs&u&B&(v&p&l&ret0&L&J&_)&->).
 cbn [OPT_MMAP] in B. change (eval s (ref mark)=Some (V a)) in A. rewrite A in B;injection B as <-.
 unfold lookup_code,drop in L;rewrite code_heap_release in L.
 cbn [binding guestFn_heap_release] in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as G U T;subst p l ret0. cbn [routine guestFn_heap_release panLang.body] in J.
 match type of J with run (Seq (Assign _ ?key ?e) _) ?g _ _ =>
 assert (D:gives g e a) by reflexivity;
 destruct (LoopCases.seq _ _ _ _ _ (fun z t1 F=>proj1 (Scratch.place g _ _ key _ _ D F)) J)
   as (h&H&K);destruct (Scratch.place g _ _ key _ _ D H) as [_ ->] end.
 destruct (Unpack.leave _ _ _ _ K) as (w&_&_&->). split;reflexivity.
Qed.
Lemma again s b a: HeapExact.heap s a->
 ((globals s |+ (HeapRoom.hp,V b)) |+ (HeapRoom.hp,V a))=globals s.
Proof.
 intros H. apply FLOOKUP_EXT. apply functional_extensionality;intro k.
 rewrite !FLOOKUP_UPDATE. destruct (decide _);[subst;exact (eq_sym H)|reflexivity].
Qed.
Definition size_ok a n :=Buffer.area a 32 /\ n<=32.
Lemma args s vs v t:from s CopySlice.name vs (Some (panSem.Return v)) t->
 exists a b c d x,vs=[V a;V b;V c;V d;V x].
Proof.
 intros (p&loc&ret&A&F&_). unfold lookup_code,CopySlice.name in A;rewrite code_buffer_read in A.
 cbn [binding guestFn_buffer_read] in A.
 destruct (_ && _)%bool eqn:B in A;[|discriminate A].
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M. cbn [params] in M.
 repeat match goal with
 | L:list.LIST_REL _ (_::_) _ |- _ => inversion L;clear L;subst
 | L:list.LIST_REL _ [] _ |- _=>inversion L;clear L;subst end.
 repeat match goal with
 | H:snd (_,One)=shape_of ?x |- _ =>destruct x as [[?]| |];try discriminate H;clear H end.
 repeat eexists.
Qed.
