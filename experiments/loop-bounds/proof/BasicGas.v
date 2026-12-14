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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal OpIndex.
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
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall Grade GradeTable.
Implicit Types (l:Level) (k n:N).
Import ChargeGas.
Implicit Types (Q:World->list Pair->Prop).
Import CoreWrites.
Import FrameLocal.

Definition access Q :=
 forall m f fs,chain m f fs->Q m (f::fs)->ready m->
 (forall x,Q (change m f 0 x) (f::fs)) /\
 (read m (exec f) 16<>W 0 -> Q (change m f 16 (fewer m (exec f))) (f::fs)) /\
 (forall x,Q (change (change m f 104 (W 0)) f 0 x) (f::fs)).
Lemma fixed Q m f fs i x :
 chain m f fs->ready m->i<280->i<>104->i<>64->i<>192->
 Q (change m f i x) (f::fs)->
 has_level (with_guard Q) Open (total m (f::fs)) (change m f i x).
Proof.
 intros C R B D L S H. exists (total m (f::fs)). split.
 - exists f,fs;split;[exact (proj1 (holds _ _ _ _ _ C B))|split;[exact H|]].
   symmetry. exact (level _ _ _ _ _ C B D L S).
 - split;[reflexivity|]. exact (still _ _ (active_same _ _ _ _ _ C B D) R).
Qed.
Theorem counter Q : access Q -> specification (with_guard Q) pc_add Open.
Proof.
 intros H vs s k r t P (f&fs&C&I&->) R F.
 destruct (pc_paid _ _ _ _ _ (proj1 (proj1 C)) F) as (x&v&->&Y).
 rewrite Y. exact (fixed _ _ _ _ 0 x C R ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (proj1 (H _ _ _ C I R) x)).
Qed.
Theorem pop Q : access Q -> specification (with_guard Q) stack_pop Open.
Proof.
 intros H vs s k r t P (f&fs&C&I&->) R F.
 pose proof (popped _ _ _ _ _ (proj1 (proj1 C)) F) as M.
 remember (image t) as m1. destruct M as [v|v X].
 - intros _. exists (total (image s) (f::fs));split.
   + exists f,fs;auto.
   + rewrite (FrameFields.awake _ R);lia.
 - exact (fixed Q _ _ _ 16 _ C R ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      (proj1 (proj2 (H _ _ _ C I R)) X)).
Qed.
Lemma halted m f fs x : chain m f fs->ready m->
 total (change (change m f 104 (W 0)) f 0 x) (f::fs)<total m (f::fs).
Proof.
 intros C R. pose proof (holds _ _ _ 104 (W 0) C ltac:(lia)) as [H D].
 rewrite (level _ _ _ 0 x H ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 assert (A:flag m f=1) by (rewrite <-(activity _ _ (proj1 C));apply FrameFields.awake,R).
 assert (B:flag (change m f 104 (W 0)) f=0).
 { unfold flag,FrameChain.awake,change.
   destruct (classical_dec _) as [[_ Y]|];[rewrite FrameStore.same in Y;contradiction|reflexivity]. }
 cbn [total]. rewrite D. unfold weight. rewrite A,B.
 unfold gas,change. rewrite !elsewhere by lia;lia.
Qed.
Theorem stop Q : access Q -> specification (with_guard Q) op_stop Terminal.
Proof.
 intros H vs s k r t P (f&fs&C&I&->) R F.
 destruct (stop_paid _ _ _ _ _ P (proj1 (proj1 C)) F) as (x&v&->&Y).
 rewrite Y. exists (total (change (change (image s) f 104 (W 0)) f 0 x) (f::fs)).
 split;[|exact (halted _ _ _ _ C R)].
 exists f,fs;split.
 - exact (proj1 (holds _ _ _ 0 x (proj1 (holds _ _ _ 104 (W 0) C ltac:(lia))) ltac:(lia))).
 - split;[exact (proj2 (proj2 (H _ _ _ C I R)) x)|reflexivity].
Qed.
Definition push_ok Q := specification (with_guard Q) (strlit "stack_push") Open.
Theorem basic Q : access Q->allowed Q->push_ok Q->correct (with_guard Q) OpIndex.basic.
Proof.
 intros A B K. constructor;[exact (pop _ A)|].
 constructor;[exact (counter _ A)|]. constructor;[exact (stop _ A)|].
 constructor;[exact K|]. constructor;[apply any_charge,CoreWrites.checks,B|constructor].
Qed.
