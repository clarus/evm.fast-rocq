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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields Leaves DecodePath.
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


Definition mode := strlit "mode".
Definition answer := strlit "result".
Definition go := strlit "go".
Definition slot := strlit "slot".
Definition credit s height k := 50*Spine.left 88 s+height+k+1.
Definition phase s a k :=
 (k=0 /\ exists b,has answer b s /\ fits b 32) \/ k=1 \/ (k=2 /\ mapped a).
Definition state_ok s a height k :=
 pool s /\ pile s a height /\ has top a s /\ has mode (W k) s /\ phase s a k.
Definition paid bound t :=
 has go (W 0) t \/ exists a height k,state_ok t a height k /\ credit t height k<bound.
Lemma release bound s key t :key<>top->key<>mode->key<>answer->key<>go->
 paid bound t->paid bound (restore key s t).
Proof.
 intros A B K D [X|(a&height&k&[P [L [H [U F]]]]&R)].
 - left;apply FrameFields.save;[auto|assumption].
 - right;exists a,height,k;split;[|exact R]. split;[exact P|split;[exact L|]].
   split;[apply FrameFields.save;[auto|exact H]|split;[apply FrameFields.save;[auto|exact U]|]].
   destruct F as [[-> [b [X Y]]]|G];[left;split;[reflexivity|exists b;split;[apply FrameFields.save;auto|exact Y]]|right;assumption].
Qed.
Ltac restore_ok := apply release;[discriminate|discriminate|discriminate|discriminate|].
Lemma coins s t height k :same s t->credit t height k=credit s height k.
Proof. unfold credit. intros H. rewrite (Spine.room _ _ _ H);reflexivity. Qed.
Lemma result0 s a height b bound :
 pool s ->pile s a height ->has top a s->has mode (W 0) s->has answer b s->fits b 32->
 credit s height 0<bound->paid bound s.
Proof.
 intros P L A B X Y R. right;exists a,height,0;split;[|exact R].
 split;[exact P|split;[exact L|split;[exact A|split;[exact B|left;split;[reflexivity|exists b;auto]]]]].
Qed.
Lemma choose s a height b bound e t : pool s ->pile s a height ->has top a s->gives s e b->fits b 32->
 credit s height 0<bound->
 run (Seq (Assign Local answer e) (Assign Local mode (lit 0))) s None t->paid bound t.
Proof.
 intros P L A G F R E. pose proof (LoopCases.sequence _ _ _ _ _ _ _ G E) as B.
 destruct (LoopCases.set _ _ _ _ _ _ (lit_ok _ 0) B) as [_ ->].
 apply (result0 _ a height b bound);[exact P|exact L| | | |exact F|exact R].
 - do 2 (apply FrameFields.other;[discriminate|]);assumption.
 - apply WordData.local.
 - apply FrameFields.other;[discriminate|apply WordData.local].
Qed.
Lemma down s a b height : old s a -> trail (memory s) (w2n a+88) b height ->pile s b height.
Proof.
 intros A T. inversion T;subst;[split;[constructor|auto]|].
 split;[eapply preserve;[exact T|right;lia|intros;reflexivity]|right;apply (old_upper s a b A);lia].
Qed.
Lemma old_top s a height : pile s a height->mapped a->old s a.
Proof.
 intros [_ [->|H]] M;[unfold mapped,lo in M;rewrite natural in M by lia;lia|assumption].
Qed.
Lemma pushed s t a b height :raised s t a->mapped a->pile s b height ->
 exists cost,headroom (memory t) a cost /\ trail (memory t) (w2n a+88) b height /\
 pool t /\ old t a /\ Spine.left 88 t+1<=Spine.left 88 s.
Proof.
 intros [[P [A [Y [[g [G L]] E]]]] [cost H]] M [T K].
 exists cost;split;[exact H|split].
 - inversion T;subst;[constructor|].
   assert (B:old s b) by (destruct K as [->|K];[unfold mapped,lo in *;rewrite natural in * by lia;lia|exact K]).
   eapply preserve;[exact T|right|intros w X;exact (E _ (old_upper s b w B X))].
   destruct B as [_ [h [D J]]]. unfold cursor in D,G. rewrite G in D;injection D as <-;lia.
 - split;[exact P|split;[split;[exact Y|exists a;split;[exact A|lia]]|]].
   apply (Spine.decrease_ptr 88 s t g a ltac:(unfold pitch;lia) M L G A).
Qed.
