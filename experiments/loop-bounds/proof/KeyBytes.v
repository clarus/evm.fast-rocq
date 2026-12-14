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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices NibbleStores.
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
Lemma code_key_to_nibbles : FLOOKUP installed (strlit "key_to_nibbles")=binding guestFn_key_to_nibbles.
Proof. exact (eq_refl (binding guestFn_key_to_nibbles) <: FLOOKUP installed (strlit "key_to_nibbles")=binding guestFn_key_to_nibbles). Qed.
Definition owner := routine guestFn_key_to_nibbles.
Definition quad := match owner with Dec _ _ _ (Seq (While _ p) _)=>p|_=>Skip end.
Definition single := match owner with Dec _ _ _ (Seq _ (Seq (While _ p) _))=>p|_=>Skip end.
Definition pass k p := While (cond lenkey k) p.
Lemma form :owner=Dec index One (lit 0)
 (Seq (pass 4 quad) (Seq (pass 1 single) (panLang.Return (lit 0)))).
Proof. reflexivity. Qed.
Definition test k p := follows lenkey dest k p /\ band k p /\ safe k p.
Ltac done :=
 split;[repeat split;reflexivity|split;[apply first;[lia|discriminate|discriminate]|]];
 repeat first [apply dec;[discriminate|discriminate|]|
  apply (write _ 0);[lia|]|apply (write _ 1);[lia|]|apply (write _ 2);[lia|]|
  apply (write _ 3);[lia|]|apply (write _ 4);[lia|]|apply (write _ 5);[lia|]|
  apply (write _ 6);[lia|]|apply (write _ 7);[lia|]];apply stop.
Lemma big : test 4 quad.
Proof. cbn [quad owner routine guestFn_key_to_nibbles panLang.body]. done. Qed.
Lemma little : test 1 single.
Proof. cbn [single owner routine guestFn_key_to_nibbles panLang.body]. done. Qed.
Lemma process a len k p : w2n a<=line+1->(len<=ceiling->fits a (2*len))->
 test k p ->ArrayWalk.body lenkey dest a k len p.
Proof.
 intros A M [_ [B T]] s i t C I D [X [_ U]] E.
 split;[exact (B s a i t C A I U X E)|].
 intros L P. specialize (M L);unfold fits in M.
 exact (T s a i t P ltac:(lia) U X E).
Qed.
Lemma action a len s v t : len<2^64->w2n a<=line+1->(len<=ceiling->fits a (2*len))->
 proper s->pool s->has dest a s->has lenkey (W len) s->
 run owner s (Some (panSem.Return v)) t->len<=ceiling /\ stable s t.
Proof.
 intros B A M C P Y X E. rewrite form in E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) E) as (h&G&->).
 destruct (LowerWrite.after _ _ _ _ _ G eq_refl Logic.I) as (d&H&J).
 destruct (LowerWrite.after _ _ _ _ _ J eq_refl Logic.I) as (u&F&K).
 set (g:=set_var index (V (W 0)) s) in *.
 assert (U:data lenkey dest a 0 len g).
 { split;[apply WordData.local|split;apply FrameFields.other;[discriminate|exact X|discriminate|exact Y]]. }
 destruct (many _ _ a len 4 quad g 0 d ltac:(lia) B (proj1 big) (process a len _ _ A M big)
   C ltac:(unfold Mapped.hi;lia) U H) as [D0 [T (i&I&D)]].
 specialize (T P).
 destruct (many _ _ a len 1 single d i u ltac:(lia) B (proj1 little) (process a len _ _ A M little)
   (outcome_ok _ g _ _ C H) I D F) as [_ [Q _]].
 destruct (Unpack.leave _ _ _ _ K) as (z&_&_&->). exact (conj D0 (Partition.chain s d u T (Q (proj1 T)))).
Qed.
Theorem key a len s (y:panSem.v 64) v t : len<2^64->w2n a<=line+1->(len<=ceiling->fits a (2*len))->
 proper s->pool s->from s (strlit "key_to_nibbles") [y;V (W len);V a] (Some (panSem.Return v)) t ->len<=ceiling /\ stable s t.
Proof.
 intros B A M C P (p&l&ret0&L&E&_).
 unfold lookup_code in L;rewrite code_key_to_nibbles in L. cbn [binding guestFn_key_to_nibbles] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p l ret0.
 match type of E with run _ ?g _ _ =>
 exact (action a len g _ _ B A M C P eq_refl eq_refl E) end.
Qed.
