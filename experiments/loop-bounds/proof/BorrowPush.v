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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite.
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

Definition owner := routine guestFn__rlp_validate_items_body.
Definition rec := strlit "rec".
Definition last := strlit "end".
Definition next := strlit "after".
Definition payload := strlit "payload".
Definition pos := strlit "pos".
Definition known s := SafeWord.named top s /\ SafeWord.named last s.
Definition write := Seq (local_store rec (ref next))
 (Seq (put rec 8 (ref last)) (put rec 16 (ref top))).
Definition tail := Seq (Assign Local top (ref rec))
 (Seq (Assign Local pos (ref payload)) (Assign Local last (ref next))).
Definition push := DecCall rec One SpineAlloc.alloc [lit 24]
 (Seq (local_store rec (ref next)) (Seq (put rec 8 (ref last)) (Seq (put rec 16 (ref top)) tail))).
Lemma split_step s t : run (Seq (local_store rec (ref next))
 (Seq (put rec 8 (ref last)) (Seq (put rec 16 (ref top)) tail))) s None t->
 exists (y:VM) u h,run (local_store rec (ref next)) s None y /\
 run (put rec 8 (ref last)) y None u /\ run (put rec 16 (ref top)) u None h /\image t=image h.
Proof.
 intros A. destruct (Unpack.separate _ _ _ _ _ A) as [[W _]|(y&Y&B)];[contradiction|].
 destruct (Unpack.separate _ _ _ _ _ B) as [[W _]|(u&U&C)];[contradiction|].
 destruct (Unpack.separate _ _ _ _ _ C) as [[W _]|(h&H&F)];[contradiction|].
 exists y,u,h. split;[exact Y|split;[exact U|split;[exact H|]]].
 exact (f_equal FrameFields.image (Stationary.test tail eq_refl _ _ _ F)).
Qed.
Lemma store s a t (y:VM) u : proper s->has rec a s->known s->SafeWord.named next s->
 run (local_store rec (ref next)) s None y ->
 run (put rec 8 (ref last)) y None u ->run (put rec 16 (ref top)) u None t->
 mapped a /\ outside s t a 24.
Proof.
 intros P A [[w W] [x X]] [b H] Y U T.
 destruct (BorrowWrite.first rec _ _ (ref next) b _ P A H Y) as (M&L&G&J).
 assert (K:w2n a+24<2^64) by (unfold mapped,hi in M;lia).
 destruct (field_saved rec 8 y a (ref last) x u 24 ltac:(lia) K
   (CellVars.read_set _ _ _ _ A L) (CellVars.read_set _ _ _ _ X L) U)
   as (G1&L1&J1).
 destruct (field_saved rec 16 u a (ref top) w t 24 ltac:(lia) K
   (CellVars.read_set _ _ _ _ A (eq_trans L1 L)) (CellVars.read_set _ _ _ _ W (eq_trans L1 L)) T)
   as (G2&L2&J2).
 split;[exact M|]. split;[congruence|]. split;[congruence|].
 intros c B. rewrite (J2 _ B),(J1 _ B),J. unfold UPDATE. destruct (decide _) as [D|];[subst;lia|reflexivity].
Qed.
Lemma reserved s k v t : proper s->from s SpineAlloc.alloc [V (W k)] (Some (panSem.Return v)) t ->
 exists a b,cursor s a /\ b=Scratch.fresh a k /\ v=V b /\ cursor t b /\
 kept (image s) (image t) /\ memory t=memory s.
Proof.
 intros C F. destruct (SpineAlloc.reserve s k v t C F) as (b&->&a&A&J&X&T).
 destruct (Scratch.spec s a k _ _ C A F Logic.I) as [Y H]. subst b.
 exists a,(Scratch.fresh a k). split;[exact A|split;[reflexivity|split;[reflexivity|split;[exact X|split;[|exact T]]]]].
 intros key D. rewrite H. cbn [Scratch.reserve FrameFields.reg]. rewrite FLOOKUP_UPDATE.
 unfold Spine.arena in D. destruct (decide _);[congruence|reflexivity].
Qed.
Lemma take s t : proper s->known s->SafeWord.named next s->run push s None t ->
 lower (image s) (image t).
Proof.
 intros P [[w W] [x X]] [y Y] E.
 destruct (BorrowWrite.after _ _ _ _ _ _ _ P E) as (v&u&h&(vs&F&A)&Z&B&->). injection F as <-.
 destruct (reserved _ _ _ _ P A) as (a&b&C&J&->&G&K&M).
 set (g:=Meter.later s rec (V b) u) in *.
 destruct (split_step _ _ B) as (d&i&j&R&L&H&T).
 assert (N:known g) by (split;[exists w|exists x];(apply CellVars.later;[discriminate|assumption])).
 assert (O:SafeWord.named next g) by (exists y;apply CellVars.later;[discriminate|assumption]).
 destruct (store g b _ _ _ (from_end _ _ _ _ _ P A) (WordData.local _ _ _) N O R L H) as [D U].
 change (lower (image s) (image h)). rewrite T.
 exact (narrower s g j 24 a b ltac:(unfold pitch;lia) C J G K M D U).
Qed.
