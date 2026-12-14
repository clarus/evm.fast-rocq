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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals.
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

Definition change m f := world ((FrameFields.reg m |+ (ev,V (exec f))) |+ (cc,V (cont f))) (mem m).
Lemma next m f g fs :chain m g (f::fs)->
 chain (change m f) f fs /\ apart g f /\ total (change m f) (f::fs)+gas m g<total m (g::f::fs).
Proof.
 intros [_ [D [L [x X]]]].
 assert (T:preserved m (change m f) (f::fs)) by (intros h0 I w P;reflexivity).
 assert (B:distinct (f::fs)) by (inversion D;assumption).
 assert (H:linked m (f::fs)) by (inversion L;assumption).
 assert (A:apart g f).
 { inversion D;subst. match goal with
    | M:forall g0,In g0 (f::fs)->apart g g0 |- _=>apply M;left;reflexivity end. }
 split;[|split;[exact A|rewrite (FrameCongruence.saved _ _ _ T);cbn [total];unfold weight;lia]].
 split;[split;reflexivity|]. split;[exact B|]. split.
 - exact (retain _ _ _ _ (link_eq _ _ _ _ T) (shrink _ _ _ _ T) H).
 - exists x;unfold ptr;cbn [change FrameFields.reg]. rewrite !FLOOKUP_UPDATE.
   repeat destruct (decide _);try discriminate;exact X.
Qed.
Lemma assigned s key e r t :run (Assign Global key e) s r t->
 exists v,eval s e=Some v /\ r=None /\ t=set_global key v s.
Proof.
 intros [E H];rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|reject E]. destruct (is_valid_value _ _ _ _);[|reject E].
 injection E as <- <-. exists v;auto.
Qed.
Lemma go s key e p r t :run (Seq (Assign Global key e) p) s r t->
 exists v,eval s e=Some v /\ run p (set_global key v s) r t.
Proof.
 intros E. destruct (Unpack.separate _ _ _ _ _ E) as [[W0 F]|(u&F&B)].
 - destruct (assigned _ _ _ _ _ F) as (v&_&D&_);contradiction.
 - destruct (assigned _ _ _ _ _ F) as (v&Y&_&->). exists v;auto.
Qed.
Lemma enter s f g fs m0 r t :proper s->chain (image s) g (f::fs)->opened m0 g f s->run to_parent s r t->
 exists u,proper u /\ image u=change (image s) f /\ shape m0 g u /\ run resume u r t.
Proof.
 intros P C [S [A B]] E.
 destruct (go _ _ _ _ _ _ E) as (v&Y&H).
 change (eval s (ref parent)=Some (V (exec f))) in B. rewrite B in Y;injection Y as <-.
 set (s0:=set_global ev (V (exec f)) s) in *.
 destruct (go _ _ _ _ _ _ H) as (w&Z&M). rewrite (found s0 _ _ _ _ A Z) in M.
 assert (K:read (image s0) (cont g) 8=cont f).
 { destruct C as [_ [_ [L _]]]. inversion L;subst;assumption. }
 rewrite K in M. exists (set_global cc (V (cont f)) s0).
 split;[exact P|split;[reflexivity|split;assumption]].
Qed.
