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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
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

Lemma low x y : w2n (word_add x y)<=w2n x+w2n y.
Proof. unfold word_add;rewrite w2n_n2w. apply N.Div0.mod_le. Qed.
Lemma after_refill m f w : gas (move m (exec f) w) f<=gas m f.
Proof.
 unfold move,gas. repeat first [rewrite same | rewrite elsewhere by lia].
 change (w2n (W 0)) with 0. rewrite N.add_0_r. apply low.
Qed.
Lemma after_event m f m1 : event m (exec f) m1 -> gas m1 f<=gas m f.
Proof.
 intro A. destruct A;unfold gas,erased,halt_at;
 repeat first [rewrite same | rewrite elsewhere by lia];try reflexivity.
 change (w2n (W 0)) with 0. lia.
Qed.
Lemma after_mark m f m1 : separate f-> mark m (exec f) (cont f) m1 -> gas m1 f<=gas m f.
Proof.
 intros D (w&m0&E&->). eapply N.le_trans;[|exact (after_refill m f w)].
 eapply N.le_trans;[|exact (after_event _ _ _ E)].
 unfold gas. rewrite !ev_stable by (try assumption;lia);reflexivity.
Qed.
Lemma effects m f m1 : mark m (exec f) (cont f) m1 -> inside m m1 f.
Proof.
 intros (w&m0&E&->). eapply merge;[|apply write_cc;lia]. destruct E;
 unfold move,erased,halt_at;
 repeat first [apply write_ev;lia|eapply merge;[|apply write_ev;lia]].
Qed.
Lemma links m f m1 : separate f->mark m (exec f) (cont f) m1 ->same_links m m1 f.
Proof.
 intros D (w&m0&E&->). destruct E;unfold same_links,erased,halt_at,move;
 repeat split;rewrite elsewhere by lia;repeat rewrite cc_stable by (try assumption;lia);reflexivity.
Qed.
Lemma inactive m f m1 : mark m (exec f) (cont f) m1 ->flag m1 f=0.
Proof.
 intros (w&m0&E&->). unfold flag,awake. rewrite same.
 destruct (classical_dec _) as [[X _]|];[discriminate X|reflexivity].
Qed.
Theorem accounted m f fs m1 : chain m f fs -> mark m (exec f) (cont f) m1 ->
 chain m1 f fs /\ total m1 (f::fs)+active m<=total m (f::fs).
Proof.
 intros C E. pose proof (proj1 (proj2 C)) as D.
 assert (S:separate f) by (inversion D;assumption).
 destruct (preserve _ _ _ _ (conj (effects _ _ _ E) (links _ _ _ S E)) C) as [A B].
 split;[exact A|]. cbn [total]. rewrite B,(activity _ _ (proj1 C)).
 unfold weight. rewrite (inactive _ _ _ E). pose proof (after_mark _ _ _ S E);lia.
Qed.
Definition stable (Q:World->list Pair->Prop) :=
 forall m f fs m1,chain m f fs->Q m (f::fs) ->mark m (exec f) (cont f) m1->Q m1 (f::fs).
Theorem recover_guard Q : stable Q->recover (with_guard Q).
Proof.
 intros S s k v t P (f&fs&C&H&->) R.
 destruct C as [[E F] [D [L [x X]]]].
 assert (C:chain (image s) f fs) by (repeat split;try assumption;exists x;assumption).
 pose proof (FrameException.checked _ _ _ _ _ _ P E F X R) as V.
 destruct (accounted _ _ _ _ C V) as [N B].
 exists (total (image t) (f::fs));split;[|exact B].
 exists f,fs;split;[exact N|split;[exact (S _ _ _ _ C H V)|reflexivity]].
Qed.
Theorem recover_chain : recover FrameChain.budget.
Proof.
 intros s k v t P (f&fs&C&->) R.
 destruct C as [[E F] [D [L [x X]]]].
 assert (C:chain (image s) f fs) by (repeat split;try assumption;exists x;assumption).
 pose proof (FrameException.checked _ _ _ _ _ _ P E F X R) as V.
 destruct (accounted _ _ _ _ C V) as [N B].
 exists (total (image t) (f::fs));split;[|exact B].
 exists f,fs;split;[exact N|reflexivity].
Qed.
