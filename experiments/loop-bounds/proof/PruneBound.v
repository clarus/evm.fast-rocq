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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence PruneSites PruneDown.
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
Import PruneSites.
Import PruneDown.

Lemma allowance : Allowances.cap sites (While SpineBound.condition ascend)=Some (capacity 40).
Proof. vm_compute;reflexivity. Qed.
Lemma unwind : disjoint->forall s,live loops s ->has top (W 0) s ->Lexical.scan sites loops s.
Proof.
 intros D s L A. split;[apply Lexical.quiet;vm_compute;reflexivity|]. intros t H.
 pose proof (Successor.next _ _ _ _ L (Seen.lhs _ _ _)) as R.
 change (live (While (Octets.nz go) descend) s) in R.
 destruct (SpineLoop.runs _ _ _ no_break (PruneDown.bound D) s [] t R (Spine.empty _ _ A) H) as (stk&I&B).
 pose proof (Spine.cap 40 s ltac:(unfold pitch;lia)) as K.
 split;[|intros;exact Logic.I].
 change (Lexical.scan sites (While SpineBound.condition ascend) t).
 intros Y. split.
 - intros n V fuel. rewrite allowance in V. injection V as <-.
   pose proof (PruneSites.cap D t stk Y I fuel) as U. unfold balance in B. change (depth []) with 0 in B. lia.
 - intros. apply Lexical.quiet;vm_compute;reflexivity.
Qed.
Lemma checked : disjoint ->LexicalScan.checked sites owner.
Proof.
 intros D s L. rewrite shape in L |- *.
 intros v V H. injection V as <-.
 pose proof (Successor.next _ _ _ _ L (Seen.scope _ _ _ _ _ _ (lit_ok s 0) eq_refl)) as L1.
 set (g:=set_var top (WordData.V (W 0)) s).
 intros x B Y. injection B as <-.
 pose proof (Successor.next _ _ _ _ L1 (Seen.scope _ _ _ _ _ _ (lit_ok g 0) eq_refl)) as L2.
 set (h:=set_var res (WordData.V (W 0)) g).
 intros y J X. injection J as <-.
 pose proof (Successor.next _ _ _ _ L2 (Seen.scope _ _ _ _ _ _ (lit_ok h 1) eq_refl)) as L3.
 apply (unwind D _ L3). repeat first [apply WordData.local|apply FrameFields.other;[discriminate|]].
Qed.
Theorem limit : disjoint ->times Allowances.pop 777623949.
Proof.
 intros D. exact (LexicalScan.attained _ _ _ _ (LexicalPlan.run _ _ covered (checked D)) allowance).
Qed.
