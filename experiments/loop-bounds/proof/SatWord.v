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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple HeapRoom ScratchArena HeaderReturn LastDigit NormalBits ShiftMask DivideCode .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars .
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
Import FrameStore FrameFields WordData.
Implicit Types (val resultv:panSem.v 64).

Lemma code_sat_word : FLOOKUP installed (strlit "sat_word")=binding guestFn_sat_word.
Proof. exact (eq_refl (binding guestFn_sat_word) <: FLOOKUP installed (strlit "sat_word")=binding guestFn_sat_word). Qed.
Lemma code_ceil32 : FLOOKUP installed (strlit "ceil32")=binding guestFn_ceil32.
Proof. exact (eq_refl (binding guestFn_ceil32) <: FLOOKUP installed (strlit "ceil32")=binding guestFn_ceil32). Qed.
Lemma code_words_of : FLOOKUP installed (strlit "words_of")=binding guestFn_words_of.
Proof. exact (eq_refl (binding guestFn_words_of) <: FLOOKUP installed (strlit "words_of")=binding guestFn_words_of). Qed.
Lemma code_extend_memory_cost1 : FLOOKUP installed (strlit "extend_memory_cost1")=binding guestFn_extend_memory_cost1.
Proof. exact (eq_refl (binding guestFn_extend_memory_cost1) <: FLOOKUP installed (strlit "extend_memory_cost1")=binding guestFn_extend_memory_cost1). Qed.
Lemma code_charge_with_memory : FLOOKUP installed (strlit "charge_with_memory")=binding guestFn_charge_with_memory.
Proof. exact (eq_refl (binding guestFn_charge_with_memory) <: FLOOKUP installed (strlit "charge_with_memory")=binding guestFn_charge_with_memory). Qed.
Definition high b c d:=word_or b (word_or c (word_or d (W 0))).
Definition saturated val:=match val with
 | panSem.RStruct [panSem.Val (Word a);panSem.Val (Word b);panSem.Val (Word c);panSem.Val (Word d)]=>
   if bool_decide (high b c d=W 0) then a else W ReachGuard.last
 | _=>W ReachGuard.last end.
Lemma word a b c d:saturated (assemble a b c d)=
 (if bool_decide (high b c d=W 0) then a else W ReachGuard.last).
Proof. reflexivity. Qed.
Lemma zero a b:word_or a b=W 0->a=W 0 /\ b=W 0.
Proof.
 intros M. pose proof (WORD_OR_ABSORB a b) as A. pose proof (WORD_OR_ABSORB b a) as B.
 rewrite WORD_OR_COMM in B. rewrite M in A,B. unfold W in *.
 destruct (WORD_AND_CLAUSES a) as (_&_&_&E&_);destruct (WORD_AND_CLAUSES b) as (_&_&_&F&_);split;[exact (eq_trans (eq_sym A) E)|exact (eq_trans (eq_sym B) F)].
Qed.
Definition sat:=strlit "sat_word".
Definition iz:=strlit "u256_is_zero".
Lemma computed s val v t :from s sat [val] (Some (panSem.Return v)) t->v=V (saturated val).
Proof.
 intros (p&l&ret0&A&F&_). unfold lookup_code,sat in A;rewrite code_sat_word in A.
 cbn [binding guestFn_sat_word] in A.
 destruct (_ && _)%bool eqn:B in A;[|discriminate A].
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M;cbn [params] in M.
 assert (Y:shape_of val=Quartet.four) by (inversion M;subst;cbn [snd] in *;symmetry;assumption).
 destruct (Quartet.quad _ Y) as (a&b&c&d&->).
 injection A as V1 U Z;subst p l ret0. rewrite word.
 cbn [routine guestFn_sat_word panLang.body] in F.
 destruct (Unpack.separate _ _ _ _ _ F) as [[W0 E]|(u&E&J)];
 destruct (FrameFields.nonzero_case _ _ _ _ _ _ E) as [[G K]|(w&G&P&K)].
 - contradiction (W0 (proj1 (LoopCases.skip _ _ _ K))).
 - change (Some (V (high b c d))=Some (V w)) in G. injection G as <-.
   destruct (Unpack.leave _ _ _ _ K) as (z&H&T&_). injection T as <-. injection H as <-.
   destruct (bool_decide _) eqn:T0;[apply bool_decide_spec in T0;contradiction|reflexivity].
 - change (Some (V (high b c d))=Some (V (W 0))) in G. assert (E0:high b c d=W 0) by (apply (f_equal (fun v=>match v with Some (panSem.Val (Word y))=>y|_=>W 0 end)) in G;exact G).
   destruct (LoopCases.skip _ _ _ K) as [_ ->].
   destruct (Unpack.leave _ _ _ _ J) as (z&H&T&_). injection T as <-.
   change (Some (V a)=Some v) in H. injection H as <-. rewrite E0;reflexivity.
 - destruct (Unpack.leave _ _ _ _ K) as (z&_&T&_);discriminate T.
Qed.


Lemma is_zero s val v t :from s iz [val] (Some (panSem.Return (V v))) t-> v<>W 0->saturated val=W 0.
Proof.
 intros (p&l&ret0&A&F&_) X. unfold lookup_code,iz in A;rewrite code_u256_is_zero in A.
 cbn [binding guestFn_u256_is_zero] in A.
 destruct (_ && _)%bool eqn:B in A;[|discriminate A].
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M;cbn [params] in M.
 assert (Y:shape_of val=Quartet.four) by (inversion M;subst;cbn [snd] in *;symmetry;assumption).
 destruct (Quartet.quad _ Y) as (a&b&c&d&->).
 injection A as V1 U Z;subst p l ret0. rewrite word.
 cbn [routine guestFn_u256_is_zero panLang.body] in F.
 destruct (Unpack.separate _ _ _ _ _ F) as [[W0 E]|(u&E&J)].
 - destruct (FrameFields.equal_case _ _ _ _ _ _ E) as [[G _]|(w&_&_&K)].
   + change (Some (V (word_or a (high b c d)))=Some (V (W 0))) in G.
     apply (f_equal (fun v=>match v with Some (panSem.Val (Word y))=>y|_=>W 0 end)) in G.
     destruct (zero a (high b c d) G) as [-> R]. rewrite R;reflexivity.
   + contradiction (W0 (proj1 (LoopCases.skip _ _ _ K))).
 - destruct (LoopCases.ret _ _ _ _ _ (lit_ok u 0) J) as [H _]. injection H as ->;contradiction.
Qed.
Lemma numeric w :w2n w<=ReachGuard.last.
Proof. unfold ReachGuard.last;pose proof (word_span w);lia. Qed.
Lemma shape v:shape_of v=One->exists w,v=V w.
Proof. destruct v as [[w]| |];try discriminate;intros;exists w;reflexivity. Qed.
