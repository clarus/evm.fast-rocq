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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO HeaderReturn HeapRoom HeapFlow HeapTest Protected Carried BlockCode Subfields.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Import Lexical.
Import LexicalScan.
Import FrameCode FrameFields FrameChain FrameStore FrameCall Completion.
Implicit Types (m:World) (f g:Pair) (fs:list Pair) (Q:World->list Pair->Prop) (K:World->Prop).
Implicit Types (n k i j:N) (x y:word 64).



From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields WordData.
Implicit Types (key:varname) (vs:list (v 64)) (id:funname).
Import ArenaOrder.


Import NewPointer.


Import OpenCode.

Import FrameCode FrameFields Completion FrameCall FrameCode.


Definition zero m :=exists a,ptr m ev a /\ read m a 160=W 0.
Lemma clean s v t :zero (image s)->run JournalUndo.epi_code s (Some (panSem.Return v)) t->image t=image s.
Proof.
 intros [a [P H]] E.
 destruct (NoReturn.last (If (nz (field ev 160)) (issue JournalUndo.state_undo [field cc 24]) Skip)
  _ _ _ _ eq_refl E) as (u&B&C).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok u 0) C) as [_ ->].
 destruct (nonzero_case _ _ _ _ _ _ B) as [[_ G]|(w&X&D&G)].
 - destruct (LoopCases.skip _ _ _ G) as [_ ->];reflexivity.
 - pose proof (FrameStore.known _ _ _ _ _ P (cell_read _ _ _ _ X)) as K. rewrite H in K;congruence.
Qed.
Lemma passed s t :zero (image s)->FrameCall.returns s epi [] t->image t=image s.
Proof.
 intros H (v&p&l&ret0&L&E&T). unfold lookup_code in L;rewrite JournalUndo.code in L.
 cbn [binding guestFn_frame_epilogue] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U Y Z;subst p l ret0.
 match type of E with run _ ?u _ _ =>exact (clean u _ _ H E) end.
Qed.
Definition bottom m :=exists b,ptr m cc b /\ read m b 16=W 0.
Lemma not_child m :bottom m->~subframe m.
Proof.
 intros [b [P B]] (w&F&N). rewrite (FrameStore.known _ _ _ _ _ P F) in B;contradiction.
Qed.
Lemma success m :zero m->bottom m->RootDone.remains m.
Proof.
 intros A B s t P <- E. rewrite (passed _ _ A E);apply not_child,B.
Qed.
Lemma end_of m f :FrameChain.chain m f []->bottom m.
Proof.
 intros [[E D] [_ [L _]]]. exists (cont f);split;[exact D|inversion L;assumption].
Qed.
Definition recorded m a :=write m a 32 (W 1).
Lemma complete m f :FrameChain.chain m f []->zero m->RootDone.closed (recorded m (cont f)).
Proof.
 intros C [a [P H]]. destruct C as [[E D] [B [L _]]].
 pose proof (ArenaOrder.determined _ _ _ _ P E) as F;subst a.
 assert (S:FrameChain.separate f) by (inversion B;assumption).
 split.
 - exists (cont f);split;[exact D|apply FrameStore.same].
 - apply success.
   + exists (exec f);split;[exact E|unfold recorded;rewrite FrameCongruence.ev_stable by (try assumption;lia);exact H].
   + exists (cont f);split;[exact D|unfold recorded;rewrite FrameStore.elsewhere by lia;inversion L;assumption].
Qed.
