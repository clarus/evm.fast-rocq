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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas.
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

Definition change m f i x := write m (exec f) i x.
Definition steady m f m1 := governed m m1 f /\ flag m1 f=flag m f.
Lemma changed m f i x : separate f->i<280->governed m (change m f i x) f.
Proof.
 intros D B. split;[apply write_ev,B|]. unfold same_links,change.
 repeat split;apply cc_stable;try assumption;lia.
Qed.
Lemma constant m f i x : separate f->i<280->i<>104->steady m f (change m f i x).
Proof.
 intros D B N. split;[apply changed;assumption|]. unfold flag,awake,change.
 rewrite cc_stable,elsewhere by (try assumption;lia). reflexivity.
Qed.
Lemma holds m f fs i x : chain m f fs->i<280->
 chain (change m f i x) f fs /\ total (change m f i x) fs=total m fs.
Proof.
 intros C B. apply preserve;[|assumption]. apply changed;[|assumption].
 destruct C as [_ [D _]];inversion D;assumption.
Qed.
Lemma active_same m f fs i x : chain m f fs->i<280->i<>104->
 active (change m f i x)=active m.
Proof.
 intros C B N. pose proof (proj1 (proj2 C)) as D.
 assert (S:separate f) by (inversion D;assumption).
 rewrite (activity _ _ (proj1 (proj1 (holds m f fs i x C B)))),(activity _ _ (proj1 C)).
 exact (proj2 (constant _ _ _ _ S B N)).
Qed.
Lemma still m m1 : active m1=active m->ready m->ready m1.
Proof.
 unfold active. destruct (classical_dec _),(classical_dec _);try tauto;discriminate.
Qed.
Lemma level m f fs i x : chain m f fs->i<280->i<>104->i<>64->i<>192->
 total (change m f i x) (f::fs)=total m (f::fs).
Proof.
 intros C B T L G. pose proof (proj1 (proj2 C)) as D.
 assert (S:separate f) by (inversion D;assumption).
 cbn [total]. rewrite (proj2 (holds m f fs i x C B)). unfold weight.
 rewrite (proj2 (constant _ _ _ _ S B T)). unfold gas,change.
 rewrite !elsewhere by lia. reflexivity.
Qed.
Lemma drain m f fs x : chain m f fs->w2n x<=w2n (read m (exec f) 64)->
 total (change m f 64 (word_sub (read m (exec f) 64) x)) (f::fs)+w2n x=
 total m (f::fs).
Proof.
 intros C B. pose proof (proj1 (proj2 C)) as D.
 assert (S:separate f) by (inversion D;assumption).
 cbn [total]. rewrite (proj2 (holds m f fs 64 _ C ltac:(lia))). unfold weight.
 rewrite (proj2 (constant _ _ 64 _ S ltac:(lia) ltac:(lia))).
 unfold gas,change. rewrite FrameStore.same,elsewhere by lia.
 rewrite word_sub_w2n;[lia|rewrite word_ls_w2n;apply N.leb_le,B].
Qed.
Definition allowed Q :=
 forall m f fs x y,chain m f fs->Q m (f::fs)->ready m->w2n x<=w2n (read m (exec f) 64)->
 Q (charged m (exec f) x y) (f::fs).
Lemma use_gas Q m f fs x y : allowed Q ->
 chain m f fs->Q m (f::fs)->ready m->w2n x<=w2n (read m (exec f) 64)->
 has_level (with_guard Q) (GradeTable.cost x) (total m (f::fs)) (charged m (exec f) x y).
Proof.
 intros A C I R B. set (w:=word_sub (read m (exec f) 64) x).
 set (m1:=change m f 64 w).
 assert (K:chain m1 f fs) by exact (proj1 (holds _ _ _ 64 w C ltac:(lia))).
 assert (U:chain (charged m (exec f) x y) f fs) by exact (proj1 (holds _ _ _ 184 y K ltac:(lia))).
 assert (E:active (charged m (exec f) x y)=active m).
 { exact (eq_trans (active_same _ _ _ 184 y K ltac:(lia) ltac:(lia))
          (active_same _ _ _ 64 w C ltac:(lia) ltac:(lia))). }
 assert (T:total (charged m (exec f) x y) (f::fs)+w2n x=total m (f::fs)).
 { change (total (change m1 f 184 y) (f::fs)+w2n x=total m (f::fs)).
   rewrite level by (try exact K;lia). exact (drain _ _ _ _ C B). }
 exists (total (charged m (exec f) x y) (f::fs)). split.
 - exists f,fs;split;[exact U|split;[exact (A _ _ _ _ _ C I R B)|reflexivity]].
 - unfold cost. destruct (w2n x=?0) eqn:X;[apply N.eqb_eq in X|apply N.eqb_neq in X];
   split;try lia;exact (still _ _ E R).
Qed.
Theorem checks Q : allowed Q->GradeTable.checks (with_guard Q).
Proof.
 intros A x s n r t P (f&fs&C&H&->) R F.
 pose proof (effect _ _ _ _ _ (proj1 (proj1 C)) F) as M.
 remember (image t) as m1. destruct M as [v T|v y T].
 - intros _. exists (total (image s) (f::fs));split.
   + exists f,fs;auto.
   + rewrite (FrameFields.awake _ R);lia.
 - exact (use_gas Q _ _ _ _ y A C H R T).
Qed.

Lemma actual_charge s vs r t : from s charge vs r t->exists w,vs=[V w].
Proof.
 intros (p&loc&ret&A&F&_). unfold lookup_code in A;rewrite ChargeGas.code in A.
 cbn [Witness.binding guestFn_charge_gas] in A.
 destruct (_ && _)%bool eqn:B in A;[|discriminate A].
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M. cbn [params] in M.
 destruct vs as [|[[w]| |] [|v vs]];repeat match goal with
 | L:list.LIST_REL _ (_::_) _ |- _ => inversion L;clear L;subst end;
 try solve [discriminate|inversion M|match goal with H:list.LIST_REL _ nil (_::_) |- _=>inversion H end].
 exists w;reflexivity.
Qed.
Theorem any_charge J : GradeTable.checks J->specification J charge Open.
Proof.
 intros M vs s n r t P I R F.
 destruct (actual_charge _ _ _ _ F) as [w ->].
 specialize (M _ _ _ _ _ P I R F).
 destruct r as [[]|];try exact M. eapply imply;[|exact M].
 unfold cost;destruct (_=?_);reflexivity.
Qed.
