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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices NibbleStores KeyBytes.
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
Import NibbleStores.


Definition start := strlit "k".
Definition plusone := Op Add [ref pos;lit 1].
Definition pred := Op Sub [ref lenkey;lit 1].
Definition where_to := Op Add [ref dest;ref start].
Definition call := FrameCode.issue (strlit "key_to_nibbles") [plusone;pred;where_to].
Definition initial e (f:exp 64) := If e (Seq (StoreByte (ref dest) f) (Assign Local start (lit 1))) Skip.
Lemma globals_byte e (f:exp 64) s t : run (StoreByte e f) s None t->globals t=globals s.
Proof.
 intros [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[x]| | ]|],(eval s f) as [[[y]| | ]|];try reject E.
 unfold mem_store_byte in E;destruct (memory s _),(classical_dec _);[|reject E].
 injection E as <-;reflexivity.
Qed.
Lemma prefix s t a len e (f:exp 64) :pool s->has dest a s->has lenkey (W len) s->has start (W 0) s->
 run (initial e f) s None t->
 pool t /\ (w2n a<line->stable s t) /\ has dest a t /\ has lenkey (W len) t /\
 exists i,i<=1 /\ has start (W i) t.
Proof.
 intros P A H K E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&U). destruct (negb _).
 - destruct (LowerWrite.after _ _ _ _ _ U eq_refl Logic.I) as (u&B&D).
   destruct (LoopCases.set _ _ _ _ _ _ (lit_ok u 1) D) as [_ ->].
   split;[exact (same_pool s u (globals_byte _ _ _ _ B) P)|split].
   + intro M;exact (proj1 (NibbleStores.store s u a (ref dest) f P M A B)).
   + assert (L:locals u=locals s).
     { destruct B as [E0 _]. rewrite evaluate_unfold in E0;cbn [evaluate_body] in E0.
       destruct (eval s (ref dest)) as [[[x]| | ]|],(eval s f) as [[[y]| | ]|];try discriminate E0.
       unfold mem_store_byte in E0;destruct (memory s _),(classical_dec _);[|discriminate E0].
       injection E0 as <-;reflexivity. }
     split;[apply FrameFields.other;[discriminate|exact (CellVars.read_set s u _ _ A L)]|].
     split;[apply FrameFields.other;[discriminate|exact (CellVars.read_set s u _ _ H L)]|].
     exists 1;split;[lia|apply WordData.local].
 - destruct (LoopCases.skip _ _ _ U) as [_ ->].
   split;[exact P|split;[intros;exact (Partition.id s P)|]].
   split;[exact A|split;[exact H|exists 0;split;[lia|exact K]]].
Qed.
Lemma main s t a len i : 1<=len<2^64->i<=1->room a (w2n (W (2*len)))->
 proper s->pool s->has dest a s->has lenkey (W len) s->has start (W i) s->
 run call s None t->w2n a<line /\ stable s t.
Proof.
 intros D I [M _] C P A H K E. destruct (FrameCall.regular _ _ _ _ C E) as (vs&u&F&(w&B)&->).
 assert (X:gives s pred (W (len-1))) by (apply sub_n;[exact H|apply lit_ok|lia|lia]).
 assert (Y:gives s where_to (W (w2n a+i))) by (apply add_n;[exact (as_n _ _ _ (var _ _ _ A))|exact K]).
 cbn [OPT_MMAP] in F. destruct (eval s plusone) as [v|];[|discriminate F]. unfold gives in X,Y;rewrite X,Y in F.
 injection F as <-. pose proof Partition.bounded.
 assert (Q:len-1<=ceiling->w2n a+2*len<=line).
 { unfold ceiling,Mapped.hi. intro L. rewrite natural in M by lia;exact M. }
 destruct (KeyBytes.key (W (w2n a+i)) (len-1) s _ _ _ ltac:(lia) ltac:(rewrite natural;lia)
   ltac:(unfold fits;intro L;specialize (Q L);rewrite natural;lia) C P B) as [T R].
 split;[specialize (Q T);lia|exact R].
Qed.
