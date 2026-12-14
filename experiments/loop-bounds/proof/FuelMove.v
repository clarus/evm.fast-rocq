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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas.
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

Lemma trans m m1 m2 f :steady m f m1->steady m1 f m2->steady m f m2.
Proof.
 intros [[A [B [C D]]] E] [[F [G [H K]]] L].
 split;[split;[exact (merge _ _ _ _ A F)|unfold same_links;repeat split;congruence]|congruence].
Qed.
Lemma on_ev m f i x :separate f->i<280->i<>104->steady m f (write m (exec f) i x).
Proof. apply constant. Qed.
Lemma adjust m f m1 :separate f->shifted m (exec f) m1->steady m f m1.
Proof.
 intros S X. destruct X;unfold move_to_spill,unspill,add_at;
 repeat match goal with
 | |- steady ?a ?b (write ?c _ _ _) =>first [apply on_ev;[assumption|lia|lia]|
   eapply trans with (m1:=c);[|apply on_ev;[assumption|lia|lia]]]
 end.
Qed.
Lemma budget m f m1 :shifted m (exec f) m1->gas m1 f<=gas m f.
Proof.
 intros X. destruct X;unfold gas,move_to_spill,unspill,add_at;repeat first
   [rewrite FrameStore.same | rewrite FrameStore.elsewhere by lia].
 - lia.
 - rewrite word_sub_w2n by (rewrite word_ls_w2n;apply N.leb_le;assumption).
   pose proof (FrameRefund.low (read m (exec f) 192) x);lia.
 - rewrite word_sub_w2n by (rewrite word_ls_w2n;apply N.leb_le;assumption).
   pose proof (FrameRefund.low (read m (exec f) 64) x);lia.
Qed.
Lemma safe m f fs m1 :chain m f fs->shifted m (exec f) m1->
 chain m1 f fs /\ total m1 (f::fs)<=total m (f::fs) /\ active m1=active m.
Proof.
 intros C X. pose proof (proj1 (proj2 C)) as D.
 assert (S:separate f) by (inversion D;assumption).
 destruct (adjust _ _ _ S X) as [A B]. destruct (preserve _ _ _ _ A C) as [E U].
 split;[exact E|split].
 - cbn [total]. rewrite U. unfold weight. rewrite B. pose proof (budget _ _ _ X);lia.
 - rewrite (activity _ _ (proj1 E)),(activity _ _ (proj1 C));exact B.
Qed.
Definition rule Q := forall m f fs m1,chain m f fs->Q m (f::fs)->shifted m (exec f) m1->Q m1 (f::fs).
Theorem checked Q name :rule Q->(name=take \/ name=give)->
 Grade.specification (with_guard Q) name Open.
Proof.
 intros A N vs s n r t P (f&fs&C&H&->) R F.
 destruct (StateGas.effect _ _ _ _ _ _ N P (proj1 (proj1 C)) F) as [[-> X]|[v [-> E]]].
 - destruct (safe _ _ _ _ C X) as [D [B U]].
   exists (total (image t) (f::fs)). split;[exists f,fs;split;[exact D|split;[exact (A _ _ _ _ C H X)|reflexivity]]|].
   split;[exact B|exact (still _ _ U R)].
 - intros _. rewrite E. exists (total (image s) (f::fs));split.
   + exists f,fs;auto.
   + rewrite (FrameFields.awake _ R);lia.
Qed.
