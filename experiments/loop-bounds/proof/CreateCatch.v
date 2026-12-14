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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld ReturnCopy CopyStep ResumeRule ResumePaid ResumeBranch FinishResume NoEvmErr CreateDrop CreateRule CreateRecovery.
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


Import FinishGrade.



Import ResumeRule.
Implicit Types (R:World->list Pair->Prop).
Import ResumePaid.

From Candidate Require Import FeeTable.





Definition protect name args key p :=Call (Some (None,Some (exception,(key,p)))) name args.
Lemma either name args key p s r t :proper s->Trap.relevant r->run (protect name args key p) s r t->
 exists vs u,OPT_MMAP (eval s) args=Some vs /\
 ((returns s name vs u /\ r=None /\ t=set_locals (locals s) u) \/
  (exists v,fails s name vs v u /\ run p (Meter.later s key v u) r t)).
Proof.
 intros P Z [E H]. unfold protect in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [vs|] eqn:V0;[|reject E].
 rewrite (proj1 P) in E. destruct (lookup_code _ _ _) as [[q [loc ret0]]|] eqn:B;[|reject E].
 destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s loc) in E. destruct (evaluate (q,Meter.entry s loc)) as [z u] eqn:G.
 exists vs,u;split;[reflexivity|]. destruct z as [[| | | |v|id v| ]|];try reject E.
 - destruct (negb _);[reject E|]. injection E as <- <-. left;split;[|auto].
   exists v,q,loc,ret0;split;[exact B|split;[split;[exact G|apply finished]|exact Logic.I]].
 - destruct (bool_decide _) eqn:I.
   + apply bool_decide_spec in I;subst id. destruct (FLOOKUP _ _);[|reject E].
     destruct (_ && _)%bool;[|reject E]. right;exists v. split;[|split;assumption].
     exists q,loc,ret0;split;[exact B|split;[split;[exact G|split;discriminate]|exact Logic.I]].
   + injection E as T _;subst r. cbn [Trap.relevant] in Z;subst id. discriminate I.
 - injection E as T _;subst r;contradiction.
Qed.
Definition keep (keys:list varname) s t :=
 forall key w,~In key keys->has key w s->has key w t.
Lemma trial Q s g fs r t : CreateRule.rules Q->proper s->CreateRule.valid Q (image s) g fs->
 read (image s) (cont g) 16=W 2->read (image s) (exec g) 160=W 0->
 has snap (read (image s) (cont g) 96) s->has msg (read (image s) (cont g) 40) s->has child (exec g) s->
 Trap.relevant r->run build s r t->
 r=None /\ CreateRule.settled Q (image s) g fs (image t) /\ keep [err] s t.
Proof.
 intros M P I K N H X Y Z E. pose proof (proj2 (proj2 M)) as A.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) E) as (h&G&->).
 set (s0:=set_var err (V (W 0)) s) in *.
 destruct (either _ _ _ _ s0 _ _ P Z G) as (vs&u&V0&T).
 cbn [OPT_MMAP] in V0.
 pose proof (var _ _ _ (FrameFields.other s err msg (V (W 0)) _ ltac:(discriminate) X)) as X0.
 pose proof (var _ _ _ (FrameFields.other s err child (V (W 0)) _ ltac:(discriminate) Y)) as Y0.
 unfold gives in X0,Y0. fold s0 in X0,Y0. rewrite X0,Y0 in V0;injection V0 as <-.
 destruct T as [([v F]&->&->)|(v&F&B)].
 - split;[reflexivity|split;[exact (A s0 _ _ _ _ P I K N F Logic.I)|]].
   intros j w D L. apply FrameFields.save;[intro W;apply D;left;auto|].
   exact (FrameFields.other s err j _ _ ltac:(intro W;apply D;left;auto) L).
 - pose proof (A s0 _ _ _ _ P I K N F eq_refl) as U.
   destruct U as [C [D L]].
   set (s1:=Meter.later s0 err v u) in *.
   assert (K1:read (image s1) (cont g) 16=W 2) by (rewrite D by lia;exact K).
   assert (H1:has snap (read (image s1) (cont g) 96) s1).
   { rewrite D by lia. apply CellVars.later;[discriminate|]. apply FrameFields.other;[discriminate|exact H]. }
   destruct (CreateRecovery.caught _ s1 g fs _ _ M (from_end _ _ _ _ _ P F) C K1 H1 Z B)
   as [-> [T O]].
   split;[reflexivity|split].
   + exact (CreateRule.trans Q (image s0) g fs (image s1) (image h) (conj C (conj D L)) T).
   + intros j w R J. assert (B0:j<>err) by (intro W;apply R;left;auto).
     apply FrameFields.save;[exact B0|]. refine (CellVars.read_set s1 h _ _ _ O).
     apply CellVars.later;[exact B0|]. apply FrameFields.other;assumption.
Qed.
