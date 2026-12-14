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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices Uncompact ResolveStep DecodeStack PackRecord PackFields Leaves DecodePath DecodeCredit DecodePush Columns DecodeResolve DecodePop.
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

Import DecodeCredit.

Import Columns.
Import DecodePop.

Definition last := strlit "bv".
Definition occ := strlit "occ".
Definition field i := RField i (ref last).
Definition increase e (f:exp 64) := If e (Assign Local occ f) Skip.
Definition save e (f g:exp 64) := If e
 (Seq (put br 160 (field 1)) (Seq (put br 168 (field 2)) (increase f g))) Skip.
Definition tail e (f g h0:exp 64) xs := Seq (save e f g) (Seq (If h0 (fault xs) Skip) (close br)).
Definition finish e args (f g j0 k0 h0:exp 64) xs :=
 Dec (strlit "arr2") One e (DecCall last Quartet.four (strlit "rlp_item") args
 (Dec occ One f (tail g j0 k0 h0 xs))).
Definition saved s t :=stable s t /\ same s t /\ CellVars.apart [occ] s t.
Lemma after s t e (f:exp 64) :pool s->run (increase e f) s None t->saved s t.
Proof.
 intros P E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&U). destruct (negb _).
 - destruct (Unpack.setting _ _ _ _ _ U) as (v&_&_&->).
   split;[exact (Partition.id s P)|split;[reflexivity|apply CellVars.under;[left;reflexivity|apply CellVars.same;reflexivity]]].
 - destruct (LoopCases.skip _ _ _ U) as [_ ->].
   split;[exact (Partition.id s P)|split;[reflexivity|apply CellVars.same;reflexivity]].
Qed.
Lemma on_save s t d v e (f g:exp 64) :pool s->has br d s->fits d 176->CellVars.data s last v->shape_of v=Quartet.four->
 run (save e f g) s None t->saved s t.
Proof.
 intros P D F A Y E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&U). destruct (negb _).
 - destruct (Quartet.quad _ Y) as (x&a&b&c&->).
   destruct (LowerWrite.after _ _ _ _ _ U eq_refl Logic.I) as (u&B&J).
   destruct (LowerWrite.after _ _ _ _ _ J eq_refl Logic.I) as (h&G&K).
   assert (X:gives s (field 1) a) by (unfold gives,field,ref;cbn [eval];rewrite A;reflexivity).
   destruct (LowerWrite.field s br d 160 _ a u P ltac:(unfold fits in F;lia) D X B) as [R L].
   assert (W:gives u (field 2) b) by (unfold gives,field,ref;cbn [eval];rewrite L,A;reflexivity).
   destruct (LowerWrite.field u br d 168 _ b h (proj1 R) ltac:(unfold fits in F;lia)
   (CellVars.read_set s u _ _ D L) W G) as [Q N].
   destruct (after h t _ _ (proj1 Q) K) as (T&_&M).
   pose proof (Partition.chain _ _ _ R (Partition.chain _ _ _ Q T)) as H.
   split;[exact H|split;[exact (proj1 (proj2 H))|eapply CellVars.join;[apply CellVars.same|exact M];congruence]].
 - destruct (LoopCases.skip _ _ _ U) as [_ ->].
   split;[exact (Partition.id s P)|split;[reflexivity|apply CellVars.same;reflexivity]].
Qed.
Lemma run_tail s t a b d height bound e (f g h0:exp 64) xs v :
 proper s->pool s->base s a b height->has top a s->has mode (W 0) s->has br d s->fits d 176->
 CellVars.data s last v->shape_of v=Quartet.four->credit s height 0<bound->
 run (tail e f g h0 xs) s None t->paid bound t.
Proof.
 intros C P L A X D F Y Z R E.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (u&B&J).
 destruct (on_save s u d v _ _ _ P D F Y Z B) as (T&H&K).
 pose proof (Terminal.guard u h0 xs _ None _ (outcome_ok _ _ _ _ C B) Logic.I J) as G.
 refine (pop u t br a b d height bound _ _ (proj1 T) (keep_base _ _ _ _ _ T L)
 (CellVars.except s u _ top a K _ A) (CellVars.except s u _ mode _ K _ X)
 (CellVars.except s u _ br d K _ D) _ _ G);try discriminate;try solve [intros [Y0|Y0];[discriminate|contradiction]].
 - unfold fits in *;lia.
 - rewrite (coins s u _ _ H);assumption.
Qed.
Lemma finish_ok s t a b d height bound e args (f g j0 k0 h0:exp 64) xs :
 proper s->pool s->base s a b height->has top a s->has mode (W 0) s->has br d s->fits d 176->
 credit s height 0<bound->run (finish e args f g j0 k0 h0 xs) s None t->paid bound t.
Proof.
 intros C P L A X D F R E.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (z&u&_&_&G&->).
 set (q0:=set_var (strlit "arr2") z s) in *.
 destruct (BorrowWrite.after _ _ _ _ _ q0 _ C G) as (v&h&j&(vs&_&B)&Y&H&->).
 destruct (Unpack.scope _ _ _ _ _ _ _ H) as (w&l&_&_&J&->).
 do 3 restore_ok.
 pose proof (Partition.read (strlit "rlp_item") vs q0 v h eq_refl C P B) as T.
 set (m0:=set_var occ w (Meter.later q0 last v h)) in *.
 refine (run_tail m0 l a b d height bound _ _ _ _ _ v (from_end q0 _ _ _ _ C B)
  (proj1 T) (keep_base s m0 a b _ T L) _ _ _ F _ Y _ J).
 - apply FrameFields.other;[discriminate|apply (CellVars.later q0 h last top);[discriminate|apply FrameFields.other;[discriminate|exact A]]].
 - apply FrameFields.other;[discriminate|apply (CellVars.later q0 h last mode);[discriminate|apply FrameFields.other;[discriminate|exact X]]].
 - apply FrameFields.other;[discriminate|apply (CellVars.later q0 h last br);[discriminate|apply FrameFields.other;[discriminate|exact D]]].
 - apply CellVars.other;[discriminate|apply CellVars.put].
 - rewrite (coins s m0 _ _ (proj1 (proj2 T)));assumption.
Qed.
