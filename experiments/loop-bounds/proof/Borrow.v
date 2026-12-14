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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow.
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

Definition kept g worldB := forall key,key<>arena ->
 FLOOKUP (FrameFields.reg worldB) key=FLOOKUP (FrameFields.reg g) key.
Definition shelter g worldB := forall a,ptr g arena a ->
 forall b,w2n a<=w2n b ->mem worldB b=mem g b.
Definition lower g worldB := kept g worldB /\ shelter g worldB /\
 (forall a,ptr g arena a->exists b,ptr worldB arena b /\ w2n b<=w2n a).
Definition neutral g worldB := kept g worldB /\ shelter g worldB /\
 FLOOKUP (FrameFields.reg worldB) arena=FLOOKUP (FrameFields.reg g) arena.
Lemma refl g : neutral g g.
Proof. repeat split;intros;reflexivity. Qed.
Lemma into g worldB : neutral g worldB->lower g worldB.
Proof.
 intros (A&B&C);split;[exact A|split;[exact B|]].
 intros a H. exists a;split;[unfold ptr;rewrite C;exact H|lia].
Qed.
Lemma compose g worldB (p0:World) : lower g worldB ->lower worldB p0 ->lower g p0.
Proof.
 intros (A&B&C) (D&E&F). split;[intros f K;rewrite (D _ K);apply A,K|].
 split.
 - intros a H b X. destruct (C _ H) as (w&W&U).
   rewrite (E _ W b ltac:(lia));exact (B _ H b X).
 - intros a H. destruct (C _ H) as (w&W&U),(F _ W) as (y&Y&J). exists y;split;[assumption|lia].
Qed.
Lemma lower_order : WorldFlow.order lower.
Proof. constructor;[intros;apply into,refl|intros;eapply compose;eassumption]. Qed.
Lemma neutral_order : WorldFlow.order neutral.
Proof.
 constructor;[exact refl|]. intros v w A u B.
 destruct (compose _ _ _ (into _ _ B) (into _ _ A)) as (D&E&_).
 split;[exact D|split;[exact E|]]. rewrite (proj2 (proj2 A)). exact (proj2 (proj2 B)).
Qed.
Lemma no_writes R : WorldFlow.order R ->WorldFlow.valid R [].
Proof. intros _ f H. discriminate H. Qed.
Lemma convert R f : WorldFlow.safe eq f->WorldFlow.order R->WorldFlow.safe R f.
Proof.
 intros A B vs p l ret0 L s v t C E. rewrite <- (A _ _ _ _ L _ _ _ C E). apply (WorldFlow.id _ B).
Qed.
Lemma eq_order : WorldFlow.order eq.
Proof. constructor;congruence. Qed.
Lemma passed R f vs v s t : WorldFlow.safe R f->proper s->
 from s f vs (Some (panSem.Return v)) t->R (image s) (image t).
Proof.
 intros M C (p&l&ret0&L&E&_).
 exact (M _ _ _ _ L (Meter.entry s l) _ _ C (proj1 E)).
Qed.
Definition reads := [strlit "rlp_fail";strlit "rlp_read_length";strlit "rlp_item_header";
 strlit "rlp_item_total_unchecked";strlit "htab_find_leaf";strlit "memeq";strlit "htab_get";
 strlit "nodedb_lookup";strlit "scratch_mark";strlit "mpt_fail"].
Definition pure := WorldFlow.extend [] reads.
Lemma reads_ok : WorldFlow.valid eq pure.
Proof. eapply WorldFlow.checked;[exact eq_order|exact (no_writes _ eq_order)|vm_cast_no_check (eq_refl true)]. Qed.
Lemma permits R : WorldFlow.order R->WorldFlow.valid R pure.
Proof. intros M name H;exact (convert R name (reads_ok _ H) M). Qed.
