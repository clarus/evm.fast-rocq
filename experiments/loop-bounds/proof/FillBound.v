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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence FillCode SafeWord FillStore FillSearch FillBoot.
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
Import FillCode.
Import SafeWord Spine.
Import FillStore.
Import FillSearch.
Import FillBoot.

Lemma allowance : Allowances.cap sites (While guard step)=Some (2*capacity 48).
Proof. vm_compute;reflexivity. Qed.
Lemma run_loop s a : disjoint->has fr a s->linked 48 s [a]->Spine.left 48 s+1<=capacity 48 ->
 Lexical.scan sites FillCode.start s.
Proof.
 intros D A X K v V0 H. change (eval s (ref fr)=Some (V a)) in A. rewrite A in V0;injection V0 as <-.
 set (g:=set_var top (V a) s).
 split;[|intros;apply Lexical.quiet;vm_compute;reflexivity].
 intros L. split.
 - intros n B fuel. rewrite allowance in B. injection B as <-.
   assert (I:stack 48 g [a]) by
    (split;[exact (WordData.local _ _ _)|exact (Spine.holds 48 s g _ (Spine.skip _ _) X)]).
   pose proof (FillSearch.cap D g [a] L I fuel) as M.
   change (tally fuel guard step Population.single g<=Spine.left 48 s+(Spine.left 48 s+1)) in M.
   change (tally fuel guard step Population.single g<=2*capacity 48). lia.
 - intros. apply Lexical.quiet;vm_compute;reflexivity.
Qed.
Lemma after p q s t : live (Seq p q) s->run p s None t->live q t.
Proof. intros L E;exact (Successor.next _ _ _ _ L (Seen.rhs _ _ _ _ (proj1 E))). Qed.
Lemma inside p q s : live (Seq p q) s->live p s.
Proof. intros L;exact (Successor.next _ _ _ _ L (Seen.lhs _ _ _)). Qed.
Lemma prepare s a t : disjoint->live FillCode.body t->SpineAlloc.change 48 s a t->has fr a t->
 Lexical.scan sites FillCode.body t.
Proof.
 intros D L C A. split;[exact Logic.I|]. intros u U.
 destruct (SpineWrite.link 48 fr s a t (lit 0) u [] ltac:(unfold pitch;lia) Logic.I C
   (Seen.ok _ _ L) A (lit_ok t 0) U) as (P&X&V0&G&W).
 pose proof (after _ _ _ _ L U) as L1.
 split;[exact Logic.I|]. intros h H. pose proof (after _ _ _ _ L1 H) as L2.
 split;[exact Logic.I|]. intros b B. pose proof (after _ _ _ _ L2 B) as L3.
 split;[exact Logic.I|]. intros z Z.
 destruct (stores _ _ _ _ _ (CellVars.read_set _ _ _ _ A V0) G W
   (inside _ _ _ L1) H (inside _ _ _ L2) B (inside _ _ _ L3) Z) as [Y F].
 pose proof (Spine.trans _ _ _ _ Y (opening D b z (inside _ _ _ L3) Z)) as J.
 apply (run_loop _ _ D F (Spine.holds _ _ _ _ J P)). rewrite (Spine.room 48 _ _ (proj1 J)).
 exact (N.le_trans _ _ _ X (Spine.cap 48 s ltac:(unfold pitch;lia))).
Qed.
Lemma checked : disjoint->LexicalScan.checked sites owner.
Proof.
 intros D s L. rewrite root in L |- *. intros vs v u V0 A.
 pose proof (FillBoot.returned _ _ _ _ _ _ _ _ _ L V0 A) as L1.
 intros vs1 v1 u1 V1 A1.
 pose proof (FillBoot.returned _ _ _ _ _ _ _ _ _ L1 V1 A1) as L2.
 injection V1 as <-.
 destruct (SpineAlloc.reserve _ 48 _ _ (Seen.ok _ _ L1) A1) as (a&->&K).
 exact (prepare _ _ _ D L2 K (WordData.local _ _ _)).
Qed.
Theorem limit : disjoint->times Allowances.encode 1296039914.
Proof.
 intros D. exact (LexicalScan.attained _ _ _ _ (LexicalPlan.run _ _ covered (checked D)) allowance).
Qed.
