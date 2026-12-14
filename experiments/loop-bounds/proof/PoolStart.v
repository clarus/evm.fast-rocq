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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Syntax HeapFlow HeapTest Protected ScratchForty HeaderReturn HeapRoom HeapAddress BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
From InitE.InitE Require Import Parameters.
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (ks:list varname) (wide:bool) (e:exp 64) (i j k:N) (f:funname).
Import PoolRule.
Implicit Types (xs:list (exp 64)) (vs:list (v 64)) (kind:varkind).
Import PoolFacts.

Import PoolCheck.
Lemma code_mem_init : FLOOKUP installed (strlit "mem_init")=binding guestFn_mem_init.
Proof. exact (eq_refl (binding guestFn_mem_init) <: FLOOKUP installed (strlit "mem_init")=binding guestFn_mem_init). Qed.
Lemma code_frame_mem_alloc : FLOOKUP installed (strlit "frame_mem_alloc")=binding guestFn_frame_mem_alloc.
Proof. exact (eq_refl (binding guestFn_frame_mem_alloc) <: FLOOKUP installed (strlit "frame_mem_alloc")=binding guestFn_frame_mem_alloc). Qed.
Lemma code_frame_mem_release : FLOOKUP installed (strlit "frame_mem_release")=binding guestFn_frame_mem_release.
Proof. exact (eq_refl (binding guestFn_frame_mem_release) <: FLOOKUP installed (strlit "frame_mem_release")=binding guestFn_frame_mem_release). Qed.
Definition init :=FrameCode.issue reset [].
Definition tail :=match Reduced.entry with Seq _ q=>q|_=>Skip end.
Lemma form : Reduced.entry=Seq init tail.
Proof. reflexivity. Qed.
Lemma checked : guard [] tail=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma declares ds s t :evaluate_decls s ds = Some t->base_addr t=base_addr s.
Proof.
 revert s;induction ds as [|d ds IH];intros s E.
 - inversion E;reflexivity.
 - destruct d;cbn [evaluate_decls] in E;
   repeat match type of E with context[match ?z with _ => _ end] => destruct z; try discriminate end;
   exact (IH _ E).
Qed.
Lemma known inp s :Tight.ready inp s->base_addr s=W sourceBase.
Proof. intros (ctx&_&E);exact (declares _ _ _ E). Qed.
Definition make s :=set_global frame (V (W line)) (set_global arena (V (W limit)) (set_global heap (V (W sourceBase)) s)).
Theorem prepared s wide :inv (wide,Mapped.lo) (make s).
Proof.
 split.
 - exists (W sourceBase);split;[|unfold good_ptr;cbn [snd];unfold line,Partition.line,HeapRoom.high,sourceBase,Mapped.lo;rewrite natural;lia].
   unfold HeapExact.heap,ScratchArena.here,make;cbn [set_global set_globals globals];repeat rewrite FLOOKUP_UPDATE.
   repeat destruct (decide _);try discriminate;try reflexivity;exfalso;auto;congruence.
 - intro H. exists (W line),(W limit);split;[|split].
   + unfold FrameFields.ptr,make;cbn [image reg set_global set_globals globals];rewrite FLOOKUP_UPDATE;
      destruct (decide _);congruence.
   + unfold Spine.cursor,make;cbn [set_global set_globals globals];repeat rewrite FLOOKUP_UPDATE.
     repeat destruct (decide _);try discriminate;try reflexivity;unfold arena in *;congruence.
   + unfold edges,line,Partition.line,HeapRoom.high,limit;rewrite !natural;lia.
Qed.
Lemma running s v t : base_addr s=W sourceBase->
 run (routine guestFn_mem_init) s (Some (panSem.Return v)) t->globals t=globals (make s).
Proof.
 intros M E. cbn [routine guestFn_mem_init panLang.body] in E.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (u&G&J).
 destruct (LowerWrite.after _ _ _ _ _ J eq_refl Logic.I) as (h&B&K).
 destruct (LowerWrite.after _ _ _ _ _ K eq_refl Logic.I) as (g&H&L).
 assert (X:gives s BaseAddr (W sourceBase)) by (unfold gives;cbn [eval];rewrite M;reflexivity).
 destruct (Scratch.place _ _ _ _ _ _ X G) as [_ ->].
 destruct (Scratch.place _ _ _ _ _ _ (lit_ok _ limit) B) as [_ ->].
 destruct (Scratch.place _ _ _ _ _ _ (lit_ok _ line) H) as [_ ->].
 destruct (Unpack.leave _ _ _ _ L) as (z&_&_&->);reflexivity.
Qed.
Lemma start s t wide :proper s->base_addr s=W sourceBase->run init s None t->env (wide,Mapped.lo) [] t.
Proof.
 intros C X E. destruct (FrameCall.regular _ _ _ _ C E) as (args&u&V0&(v&p&l&ret0&L&G&_)&->).
 unfold lookup_code,reset in L;rewrite code_mem_init in L. cbn [binding guestFn_mem_init] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p.
 split;[exact (keep (make s) u (wide,Mapped.lo) (prepared _ wide) (running (Meter.entry s l) _ _ X G))|intros key H;contradiction].
Qed.
