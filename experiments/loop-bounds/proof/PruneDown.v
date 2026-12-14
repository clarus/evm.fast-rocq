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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence PruneSites.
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

Lemma active_node p : moves 40 false [node] p ->
 moves 40 false [] (Dec (strlit "k") One (SpineWrite.cell node 0) p).
Proof.
 intros M s stk t L I V E. destruct (TableTrace.dec_run _ _ _ _ _ _ _ L E) as (v&u&A&Y&B&K&->).
 destruct (Access.load _ _ _ A) as (a&G&_). unfold SpineWrite.field in G. apply Affine.sum_eval in G.
 destruct G as (w&z&W&R&H). set (g:=set_var (strlit "k") v s).
 refine (close_post 40 false (strlit "k") s s u stk ltac:(discriminate) _).
 refine (set_post _ _ s g _ _ eq_refl (M g stk _ B _ _ K)).
 - split;[apply FrameFields.other;[discriminate|apply I]|exact (Spine.holds 40 s g _ (Spine.skip _ _) (proj2 I))].
 - intros x [J|J];[subst x;exists w;apply FrameFields.other;[discriminate|exact W]|contradiction].
Qed.
Ltac fresh_var := vm_compute;intuition congruence.
Ltac protect D :=
 first [apply SpineStep.no_store;reflexivity|apply SpineStep.choose;protect D|
        apply TrieSilence.issued;apply TrieSilence.no_fail|
        apply protects_ok;[PruneSites.global_ok|
         first [exact (reset_cache D)|exact (zero_one D)|exact (zero_two D)|exact (shrink D)]]].
Ltac push :=
 apply SpinePush.added;[unfold pitch;lia|discriminate|fresh_var|];
 repeat (apply SpinePush.write;[unfold pitch;lia|lia|vm_compute;reflexivity|]);
 apply SpinePush.after;[vm_compute;reflexivity|apply SpineStep.no_store;reflexivity].
Ltac down D :=
 repeat first [apply SpineFlow.ignore;[reflexivity|protect D]|
        push|apply active_node|
        apply SpineStep.begin;[discriminate|fresh_var|]|
        apply SpineFlow.calls;[discriminate|fresh_var|apply TrieSilence.use;
          first [apply TrieSilence.memeq|apply TrieSilence.prefix]|]|
        apply SpineFlow.keeps;[reflexivity|vm_compute;reflexivity|protect D|]|
        apply SpineStep.branch].
Theorem bound : disjoint->moves 40 false [] descend.
Proof.
 intros D. cbn [descend descent at_fn Allowances.loops owner routine guestFn__mpt_delete_node_body body List.nth List.app].
 down D.
Qed.
Lemma no_break : Falls.plain descend.
Proof. cbn [descend descent at_fn Allowances.loops routine guestFn__mpt_delete_node_body body List.nth List.app]. plain. Qed.
