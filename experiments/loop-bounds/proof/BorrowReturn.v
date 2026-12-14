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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark.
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

Lemma settled s a t v : proper s->has mark a s ->cursor s a->
 run (Seq check (Seq release (panLang.Return (lit 0)))) s (Some (panSem.Return v)) t ->
 neutral (image s) (image t).
Proof.
 intros C X P E. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&H&K)].
 - contradiction (W (proj1 (BorrowMark.returned _ _ _ C Y Logic.I))).
 - destruct (BorrowMark.returned _ _ _ C H Logic.I) as [_ [(B&F&M) Z]].
   destruct (Unpack.separate _ _ _ _ _ K) as [[W Y]|(h&U&G)].
   + contradiction (W (Normally.fall release eq_refl _ _ _ Y Logic.I)).
   + destruct (release_ok u a h (outcome_ok _ _ _ _ C H) (CellVars.read_set _ _ _ _ X Z) U) as (Q&A&J).
     destruct (Unpack.leave _ _ _ _ G) as (w&_&_&->). change (neutral (image s) (image h)).
     split;[intros f I;rewrite (A f I);apply B,I|]. split.
     * intros w0 D y I. cbn [image mem]. rewrite J. exact (F _ D y I).
     * exact (eq_trans Q (eq_sym P)).
Qed.
Lemma verified s v t : proper s->run (routine guestFn_rlp_validate_items) s (Some (panSem.Return v)) t->
 neutral (image s) (image t).
Proof.
 intros C E. cbn [routine guestFn_rlp_validate_items panLang.body] in E.
 destruct (binding_run _ _ _ _ _ _ _ _ C E) as (u&z&(args&G&B)&[(x&h&->&Y&H&->)|(X&J&_)]).
 - injection G as <-.
   destruct (BorrowMark.save _ _ _ B Y) as [F (a&->&P)].
   destruct (Unpack.scope _ _ _ _ _ _ _ H) as (y&j&_&_&A&->).
   change (neutral (image s) (image j)). rewrite <- F.
   match type of A with run _ ?g _ _ =>
    refine (settled g a j _ (from_end _ _ _ _ _ C B) _ _ A) end.
   + apply FrameFields.other;[discriminate|apply WordData.local].
   + change (ptr (image u) arena a). rewrite F;exact P.
 - subst z;contradiction.
Qed.
Definition validate := strlit "rlp_validate_items".
Theorem restored : WorldFlow.safe neutral validate.
Proof.
 intros args p l ret0 L s v t C E.
 unfold lookup_code,validate in L. rewrite code_rlp_validate_items in L.
 cbn [binding guestFn_rlp_validate_items] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J X Y. subst p.
 exact (verified s _ _ C (conj E (Unpack.finished _))).
Qed.
Definition other := [strlit "rlp_item_total";strlit "rlp_list_count";strlit "rlp_item";strlit "rlp_decode_fully"].
Definition readers := WorldFlow.extend (validate::pure) other.
Theorem back : WorldFlow.valid neutral readers.
Proof.
 apply WorldFlow.checked;[exact neutral_order| |vm_cast_no_check (eq_refl true)].
 apply WorldFlow.add;[exact restored|exact (permits _ neutral_order)].
Qed.
Lemma plain f : HeapTest.marked readers f=true ->
 forall s vs v t,proper s->from s f vs (Some (panSem.Return v)) t->neutral (image s) (image t).
Proof. intros M s vs v t C E;exact (Borrow.passed _ _ _ _ _ _ (back _ M) C E). Qed.
