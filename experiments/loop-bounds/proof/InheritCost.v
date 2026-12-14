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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Triple.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice.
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
Implicit Types (Q:World->list Pair->Prop) (i j:N) (e:exp 64) (key:varname).
Import Saturating.
Import Reservoir.
Import Spill.
Import StateGas CoreWrites.
Import InheritCode.
Import RefundChoice.

Lemma single m f b i :separate f->i<280->i<>104->steady m f (accumulate m (exec f) b i).
Proof. intros S H D. apply FuelMove.on_ev;assumption. Qed.
Lemma fail_safe m f g :separate f->steady m f (failed m (exec f) (exec g)).
Proof.
 intros S. unfold failed. eapply FuelMove.trans;[|apply single;[assumption|lia|lia]].
 eapply FuelMove.trans;apply single;[assumption|lia|lia|assumption|lia|lia].
Qed.
Lemma success_safe m f g :separate f->steady m f (succeeded m (exec f) (exec g)).
Proof.
 intros S. unfold succeeded. eapply FuelMove.trans;[|apply single;[assumption|lia|lia]].
 apply fail_safe,S.
Qed.
Lemma repay_safe m f x :separate f->steady m f (repay_with m (exec f) x).
Proof.
 intros S. unfold repay_with,delta,add_at.
 eapply FuelMove.trans;[|apply FuelMove.on_ev;[assumption|lia|lia]].
 eapply FuelMove.trans;apply FuelMove.on_ev;[assumption|lia|lia|assumption|lia|lia].
Qed.
Lemma repayment m f x : w2n x<=w2n (read m (exec f) 192)->gas (repay_with m (exec f) x) f<=gas m f.
Proof.
 intros H. unfold gas,repay_with,delta,add_at. repeat first
   [rewrite FrameStore.same | rewrite FrameStore.elsewhere by lia].
 rewrite word_sub_w2n by (rewrite word_ls_w2n;apply N.leb_le;assumption).
 pose proof (FrameRefund.low (read m (exec f) 64) x);lia.
Qed.
Lemma error_fields m a b :
 read (failed m a b) a 64=word_add (read m a 64) (read m b 64) /\
 read (failed m a b) a 192=read m a 192.
Proof.
 unfold failed,accumulate,add_at. split;repeat first
   [rewrite FrameStore.same | rewrite FrameStore.elsewhere by lia];reflexivity.
Qed.
Lemma error_budget m f g : gas (failed m (exec f) (exec g)) f<=gas m f+gas m g.
Proof.
 unfold gas. destruct (error_fields m (exec f) (exec g)) as [K L].
 rewrite K,L. pose proof (FrameRefund.low (read m (exec f) 64) (read m (exec g) 64));lia.
Qed.
Lemma inherited m m1 f g :apart g f->steady m f m1->
 read m1 (exec g) 192=read m (exec g) 192.
Proof.
 intros D [[[_ H] _] _]. unfold read. rewrite H;[reflexivity|].
 intros E;apply (fun X=>D _ X E). left. exists 192;split;[lia|reflexivity].
Qed.
Lemma success_budget m f g :separate f->apart g f->
 gas (succeeded m (exec f) (exec g)) f<=gas m f+gas m g.
Proof.
 intros S D. unfold gas,succeeded,accumulate,add_at.
 rewrite FrameStore.same,FrameStore.elsewhere by lia.
 rewrite (inherited _ _ _ _ D (fail_safe _ _ _ S)).
 destruct (error_fields m (exec f) (exec g)) as [K L]. rewrite K,L.
 pose proof (FrameRefund.low (read m (exec f) 64) (read m (exec g) 64)).
 pose proof (FrameRefund.low (read m (exec f) 192) (read m (exec g) 192));lia.
Qed.
Inductive refund m f g : World->Prop :=
 | failure :refund m f g (failed m (exec f) (exec g))
 | pass x :w2n x<=w2n (read (succeeded m (exec f) (exec g)) (exec f) 192)->
    refund m f g (repay_with (succeeded m (exec f) (exec g)) (exec f) x).
Lemma accounting m f g m1 :separate f->apart g f->refund m f g m1->
 steady m f m1 /\ gas m1 f<=gas m f+gas m g.
Proof.
 intros S D H. destruct H.
 - split;[apply fail_safe;exact S|apply error_budget].
 - split.
   + eapply FuelMove.trans;[|apply repay_safe];apply success_safe || assumption;assumption.
   + eapply N.le_trans;[apply repayment;assumption|exact (success_budget _ _ _ S D)].
Qed.
Theorem combined m f fs g m1 :chain m f fs->apart g f->refund m f g m1->
 chain m1 f fs /\ total m1 (f::fs)<=total m (f::fs)+gas m g.
Proof.
 intros C D E. pose proof (proj1 (proj2 C)) as K.
 assert (S:separate f) by (inversion K;assumption).
 destruct (accounting _ _ _ _ S D E) as [[U T] B].
 destruct (preserve _ _ _ _ U C) as [A H].
 split;[exact A|]. cbn [total]. rewrite H. unfold weight. rewrite T. lia.
Qed.
