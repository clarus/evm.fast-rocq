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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep LoopEntry DispatchCount DispatchScope.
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

Definition start J :=
 forall s,first loop s->exists n,J (image s) n /\ n<frame_cap.
Lemma disabled s fuel : has go (W 0) s ->
 tally fuel guard step single s=0.
Proof.
 intros H. destruct fuel;[reflexivity|]. cbn [tally].
 assert (T:Contract.test s guard false) by exact (cmpnz _ _ _ (var _ _ _ H) ltac:(lia)).
 unfold Contract.test in T. rewrite T. reflexivity.
Qed.
Theorem bound J : laws J->forall fuel s k,proper s->J (image s) k->
 tally fuel guard step single s<=k+1.
Proof.
 intros M. induction fuel as [|l IH];intros s k P I;[apply N.le_0_l|].
 cbn [tally]. destruct (eval s guard) as [[[w]| | ]|] eqn:W;try apply N.le_0_l.
 destruct (negb _) eqn:T;[|apply N.le_0_l]. destruct (clock s=?0) eqn:G;[apply N.le_0_l|].
 destruct (evaluate (step,dec_clock s)) as [z u] eqn:E.
 unfold single at 1. destruct (onward z) eqn:O;[|lia].
 assert (H:good z) by (destruct z as [[]|];try discriminate O;split;discriminate).
 destruct (FrameStep.transition J (dec_clock s) k u z M P I (conj E H) O) as [Y|(n&N&B)].
 - rewrite disabled by exact Y. lia.
 - specialize (IH u n (proper_end _ _ _ _ E P) N). lia.
Qed.
Theorem turns J : laws J->start J->times Allowances.frames frame_cap.
Proof.
 intros M H. rewrite FrameCode.certified. apply LoopEntry.all.
 intros s L fuel. destruct (H s L) as (n&I&N).
 pose proof (bound _ M fuel s n (Seen.ok _ _ (first_live _ _ L)) I). lia.
Qed.
From Candidate Require Import RollOption.
From Candidate.Round Require Import LayerBound.
Theorem paid J : laws J->start J->StageBudget LayerBound.frames (2^77).
Proof. intros M H. exact (DispatchScope.frames (turns _ M H)). Qed.
