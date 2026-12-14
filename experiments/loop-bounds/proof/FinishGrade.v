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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked.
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



Definition open_call J p :=InheritLogs.ok J p.
Lemma use J name args :specification J name Open->open_call J (issue name args).
Proof.
 intros M. apply (GradeInvoke.direct J Open name args (Some None) Open Open Open Open);
 try reflexivity. intros s vs _;apply M.
Qed.
Lemma known J name args s k r t :proper s->has_level J Open k (image s)->
 (forall vs,OPT_MMAP (eval s) args=Some vs->callee J name vs Open)->
 run (issue name args) s r t->post J Open Open k r (image t).
Proof.
 intros P I M E.
 destruct (Unpack.direct (Some None) _ _ _ _ _ P E) as (u&z&(vs&V0&F)&H).
 pose proof (Grade.call J Open Open Open k _ _ _ _ _ (M _ V0) eq_refl P I F) as N.
 destruct H as [(v&->&[-> ->])|(Z&->&->)];[exact N|].
 destruct z as [[]|];try contradiction;exact N.
Qed.
Lemma single J name key x s k r t :proper s->has_level J Open k (image s)->
 has key x s->callee J name [V x] Open->
 run (issue name [ref key]) s r t->post J Open Open k r (image t).
Proof.
 intros P I A M E. eapply known;[exact P|exact I| |exact E].
 intros vs B. cbn [OPT_MMAP] in B. change (eval s (ref key)=Some (V x)) in A.
 rewrite A in B;injection B as <-. exact M.
Qed.
Definition auxiliary Q :=
 CoreWrites.allowed Q /\ BasicGas.access Q /\ PushWorld.discipline Q /\
 FuelMove.rule Q /\ specification (with_guard Q) retdata Open.
Lemma addr : ExpChecked.common mk_address=Some Open.
Proof. vm_cast_no_check (eq_refl (Some Open)). Qed.
Local Opaque ExpChecked.common.
Lemma address_ok Q :auxiliary Q->specification (with_guard Q) mk_address Open.
Proof.
 intros [C [A [B _]]].
 exact (ExpChecked.pool _ (CoreWrites.checks _ C)
 (BasicGas.basic _ A C (PushChecked.checked _ B)) _ _ addr).
Qed.
Lemma failure Q :auxiliary Q->open_call (with_guard Q) bad_tail.
Proof.
 intros [C [A [B [D T]]]]. unfold bad_tail,bonus.
 eapply GradeRules.seq with (mid:=Open).
 - apply (GradeRules.choose _ _ _ _ _ _ Open Open);[|apply GradeRules.skip|reflexivity].
   apply use,FuelMove.checked;[exact D|right;reflexivity].
 - eapply GradeRules.seq;[apply use;exact T|]. apply use,PushChecked.checked,B.
Qed.
Lemma returned Q :auxiliary Q->open_call (with_guard Q) good_tail.
Proof.
 intros [C [A [B [D T]]]]. eapply GradeRules.seq;[apply use;exact T|].
 apply use,PushChecked.checked,B.
Qed.
Lemma created Q :auxiliary Q->open_call (with_guard Q) create_tail.
Proof.
 intros M. pose proof (address_ok _ M) as K. destruct M as [C [A [B [D T]]]].
 eapply GradeRules.seq;[apply use;exact T|].
 apply (GradeInvoke.binding _ _ _ _ _ _ _ Open Open Open Open);[|reflexivity|].
 - intros s vs _;apply K.
 - apply use,PushChecked.checked,B.
Qed.
