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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Triple Carried.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame.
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
Import InheritCost.
Import FinishCode.
Import FinishLocals.


Definition ok J p :=ensures J Open p Open Open.
Definition log_call :=issue (strlit "log_append")
   [Var Global ev;panLang.Load One (Op Add [ref tab;Panop Mul [ref ix;lit 8]])].
Definition merge_call :=issue (strlit "htab_union_into") [FrameCode.field ev 136;read_child 136].
Definition permit Q :=
 forall m f fs x,chain m f fs->Q m (f::fs)->ready m->
 Q (CoreWrites.change m f 96 x) (f::fs).
Definition rule Q :=permit Q /\ ok (with_guard Q) log_call /\ ok (with_guard Q) merge_call.
Lemma fee Q : permit Q ->ok (with_guard Q) (move_cell 96).
Proof.
 intros M s k r t P (n&(f&fs&C&H&->)&B&R) E.
 destruct (FrameStore.store _ _ _ _ _ _ _ (proj1 (proj1 C)) E) as (v&Y&F).
 destruct (atom_add _ _ _ _ Y) as [x X]. destruct (F x X) as [-> [-> _]].
 destruct (BasicGas.fixed Q _ _ _ 96 x C R ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
 (M _ _ _ x C H R)) as (j&A&D&N).
 exists j;split;[exact A|split;[lia|exact N]].
Qed.
Theorem checked Q :rule Q->ensures (with_guard Q) Open append_logs Open Closed.
Proof.
 intros [M [A B]]. unfold append_logs. do 4 apply GradeRules.dec.
 eapply GradeRules.seq with (mid:=Open).
 - eapply GradeInvoke.loop with (mid:=Open);[|reflexivity].
   eapply GradeRules.seq;[exact A|apply GradeRules.assign].
 - eapply GradeRules.seq;[apply fee;exact M|].
   eapply GradeRules.seq;[exact B|apply GradeRules.exit;reflexivity].
Qed.
Definition final Q k r m :=post (with_guard Q) Open Closed k r m.
Lemma served Q k r m :final Q k r m->Trap.relevant r->
 exists n,with_guard Q m n /\ n<=k.
Proof.
 destruct r as [[]|];cbn [Trap.relevant final post];intros H A;try contradiction.
 - destruct H as (n&D&B&_). exists n;auto.
 - destruct (H A) as (n&D&B). exists n;split;[exact D|pose proof (active_le m);lia].
 - destruct H as (n&D&B);contradiction.
Qed.
Lemma after Q s a b r t :rule Q->proper s->ptr (image s) ev a->has child b s->run join s r t->
 exists x u,w2n x<=w2n (read (succeeded (image s) a b) a 192) /\
   image u=repay_with (succeeded (image s) a b) a x /\
   forall k,has_level (with_guard Q) Open k (image u)->final Q k r (image t).
Proof.
 intros M C P B E.
 destruct (InheritError.prefix _ _ _ _ _ C P B E) as (h&D&Y&G).
 assert (K:ptr (image h) ev a) by (rewrite Y;exact P).
 destruct (RefundChoice.effect _ _ _ _ _ D K G) as (x&u&v&L&Z&T&R&->).
 rewrite Y in L,T. exists x,u;split;[exact L|split;[exact T|]].
 intros k N;exact (checked _ M _ _ _ _ Z N R).
Qed.
Theorem returned Q s f g r t :rule Q->proper s->ptr (image s) ev (exec f)->
 from s receive [V (exec g)] r t->
 exists m,refund (image s) f g m /\
   forall k,has_level (with_guard Q) Open k m->final Q k r (image t).
Proof.
 intros M P H (p&loc&ret&A&F&_). unfold lookup_code,receive in A.
 rewrite code_incorporate_child_on_success in A.
 cbn [Witness.binding guestFn_incorporate_child_on_success] in A.
 destruct (_ && _)%bool;[|discriminate A]. injection A as K L U;subst p loc ret.
 match type of F with run _ ?h _ _ =>
 destruct (after Q h _ (exec g) _ _ M P H eq_refl F) as (x&u&B&T&N) end.
 exists (image u);split;[rewrite T;apply InheritCost.pass;exact B|exact N].
Qed.
