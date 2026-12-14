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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances HeapFlow Protected JournalStore MoreCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund NoReturn JournalUndo JournalEntry Rollback FrameVisits.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).
Import FrameCongruence.
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall.
Import JournalUndo.
Import JournalEntry.

Definition rule (Q:World->list Pair->Prop) :=
 forall m f fs m1,chain m f fs->Q m (f::fs) ->
 heads m m1->JournalEntry.single m m1 ->
 preserved m m1 (f::fs) /\ Q m1 (f::fs).
Lemma maintain m f fs m1 : chain m f fs->heads m m1->preserved m m1 (f::fs)->chain m1 f fs.
Proof.
 intros [[E C] [D [L [x X]]]] H P.
 split;[unfold current,ptr;rewrite !H by auto;split;assumption|].
 split;[exact D|]. split.
 - exact (retain _ _ _ _ (link_eq _ _ _ _ P) (shrink _ _ _ _ P) L).
 - exists x;unfold ptr;rewrite H by auto;assumption.
Qed.
Theorem safe Q m m1 : rule Q->Rollback.operations m m1->
 forall n,with_guard Q m n->with_guard Q m1 n.
Proof.
 intros A H. induction H as [m|m m1 m2 G T R IH];[auto|].
 intros n (f&fs&C&W0&->).
 destruct (A _ _ _ _ C W0 G T) as [P X]. apply IH.
 exists f,fs;split;[exact (maintain _ _ _ _ C G P)|split;[exact X|symmetry;apply FrameCongruence.saved,P]].
Qed.
Theorem settle Q : rule Q->FrameContract.settle (with_guard Q).
Proof.
 intros A s k t P H R. exists k;split;[|reflexivity].
 exact (safe _ _ _ A (Rollback.result _ _ P R) k H).
Qed.
From Candidate Require Import RollOption.
From Candidate.Round Require Import LayerBound.
Theorem allowance Q : FrameVisits.start (with_guard Q)->FrameRefund.stable Q->rule Q->
 action (with_guard Q) FrameCode.op FrameFields.ready ->
 action (with_guard Q) FrameCode.finish subframe ->
 StageBudget LayerBound.frames (2^77).
Proof.
 intros I X R D F. refine (FrameVisits.paid _ _ I).
 constructor;[exact D|exact F|exact (recover_guard _ X)|exact (settle _ R)].
Qed.
