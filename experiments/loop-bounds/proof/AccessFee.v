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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances DigitMemory HeapRoom .
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact LoadTemp PushData OpcodeRange OpcodeTree LoadMap MemoryRule MemoryWrite IssueCharge StoreOpcode EndFrame EndOpcode CopyOpcode MemoryMap Store256 StoreBytes SafeCall PaintEffect PaintCode PaintLoop PaintWord LowerWrite KeySpace Transient StorageMap OnlyEvm ReadOnly CellVars WorldFlow DigitsScope ScalarGlobal MaskEffect.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
Import FrameCode FrameFields FrameCall FrameContract.
Implicit Types (b k n:N).
Import Grade.
Implicit Types (l:Level).
Import GradeRules GradeInvoke.
From Candidate Require Import FeeTable.
Import GradeTable.
Implicit Types (D:grades).
Import GradeTable DispatchMap.
From Candidate Require Import RollOption.
From Candidate.Round Require Import LayerBound.
Implicit Types (Q:World->list Pair->Prop).
Import FrameChain Grade GradeTable.
Import LongGrade.
Import FrameStore FrameFields WordData.
Implicit Types (a:word 64) (i j:N) (fs:list Pair).
Import BorrowTemp MarkBack.
Implicit Types (e expr arg:exp 64).
Import LoadTemp.
Import PushData GradeTable Grade.
Implicit Types (lo hi:N).
Import OpcodeRange.
Import OpcodeTree.
Import Grade GradeTable DispatchMap FrameContract.
Import FrameFields WordData.
Implicit Types (base:word 64) (width len:N).
Import KeySpace.


Implicit Types (f g:Pair) (vs:list (panSem.v 64)).
Import FrameFields FrameStore Grade.
Lemma code_access_gas_cost : FLOOKUP installed (strlit "access_gas_cost")=Witness.binding guestFn_access_gas_cost.
Proof. exact (eq_refl (Witness.binding guestFn_access_gas_cost) <: FLOOKUP installed (strlit "access_gas_cost")=Witness.binding guestFn_access_gas_cost). Qed.
Lemma code_op_balance : FLOOKUP installed (strlit "op_balance")=Witness.binding guestFn_op_balance.
Proof. exact (eq_refl (Witness.binding guestFn_op_balance) <: FLOOKUP installed (strlit "op_balance")=Witness.binding guestFn_op_balance). Qed.
Lemma code_op_extcodesize : FLOOKUP installed (strlit "op_extcodesize")=Witness.binding guestFn_op_extcodesize.
Proof. exact (eq_refl (Witness.binding guestFn_op_extcodesize) <: FLOOKUP installed (strlit "op_extcodesize")=Witness.binding guestFn_op_extcodesize). Qed.
Lemma code_op_extcodehash : FLOOKUP installed (strlit "op_extcodehash")=Witness.binding guestFn_op_extcodehash.
Proof. exact (eq_refl (Witness.binding guestFn_op_extcodehash) <: FLOOKUP installed (strlit "op_extcodehash")=Witness.binding guestFn_op_extcodehash). Qed.
From Candidate.VisitBounds Require Import Terminal.
Definition amount:=strlit "access_gas_cost".
Definition cost:=strlit "c".
Definition entries:=[strlit "memeq";strlit "htab_find_leaf";strlit "htab_has";strlit "is_warm_address";amount].
Lemma readonly:WorldFlow.valid Logic.eq (WorldFlow.extend WorldFlow.start entries).
Proof.
 refine (WorldFlow.checked Logic.eq DigitsScope.order _ _ (WorldFlow.initial Logic.eq) _).
 vm_cast_no_check (eq_refl true).
Qed.
Lemma no_err :NoEvmErr.safe amount.
Proof. apply OnlyEvm.pool;vm_cast_no_check (eq_refl true). Qed.
Lemma price s vs v t:proper s->from s amount vs (Some (panSem.Return v)) t->
 image s=image t /\ (v=V (W 100) \/ v=V (W 3000)).
Proof.
 intros P (p&l0&ret0&A&F&_). split.
 - exact (readonly amount eq_refl _ _ _ _ A (Meter.entry s l0) _ _ P (proj1 F)).
 - unfold lookup_code,amount in A;rewrite code_access_gas_cost in A.
   cbn [Witness.binding guestFn_access_gas_cost] in A. destruct (_ && _)%bool in A;[|discriminate A].
   injection A as V1 U Z;subst p l0 ret0.
   match type of F with run _ ?g _ _=>set (m0:=g) in * end.
   destruct (Terminal.returned _ _ _ _ _ m0 _ _ P F) as (vs0&v0&u&h&_&_&_&G&_).
   destruct (Unpack.separate _ _ _ _ _ G) as [[B U]|(b0&U&V0)].
   + destruct (FrameFields.fork _ _ _ _ _ _ U) as (w0&_&M);destruct (negb _);
     [|contradiction (B (proj1 (LoopCases.skip _ _ _ M)))].
     destruct (Unpack.leave _ _ _ _ M) as (y0&Y&D&_). injection D as ->. injection Y as <-;left;reflexivity.
   + destruct (Unpack.leave _ _ _ _ V0) as (y0&Y&D&_). injection D as ->. injection Y as <-;right;reflexivity.
Qed.
Definition expression (bonus:bool):=if bonus then Op Add [ref cost;lit 100] else ref cost.
Lemma paid J (bonus:bool) (a:exp 64) p:GradeTable.checks J->ensures J Charged p Charged Closed->
 ensures J Charged (DecCall cost One amount [a] (Seq (issue GradeTable.charge [expression bonus]) p)) Open Closed.
Proof.
 intros M A s k r t P I E. apply Trap.required. intros T.
 destruct (SafeCall.exposed _ _ _ _ _ _ _ _ no_err P T E) as (vs&v&u&h&V0&F&_&G&->).
 destruct (price _ _ _ _ P F) as [L B].
 set (s0:=Meter.later s cost v u) in *.
 assert (Y:has_level J Open k (image s0)) by (change (has_level J Open k (image u));rewrite <-L;exact I).

 assert (K:exists w,gives s0 (expression bonus) w /\ GradeTable.cost w=Charged).
 { unfold s0. destruct B as [->| ->];destruct bonus;[exists (W 200)|exists (W 100)|exists (W 3100)|exists (W 3000)];split;reflexivity. }
 clear B. destruct K as (w&D&N0). assert (C:proper s0) by exact (from_end s _ _ _ _ P F).
 destruct (Unpack.separate _ _ _ _ _ G) as [[B U]|(b0&U&V1)];
 destruct (Unpack.direct (Some None) _ _ _ _ _ C U) as (h1&z0&(ys&H&L0)&R0);
 cbn [OPT_MMAP] in H;unfold gives in D;rewrite D in H;injection H as <-;
 pose proof (M w) as Z;rewrite N0 in Z;
 pose proof (Grade.call _ Open Charged Charged _ _ _ _ _ _ Z eq_refl C Y L0) as W0.
 - destruct R0 as [(y0&->&[D1 _])|(X&->&->)];[contradiction|].
   destruct z0 as [[]|];try contradiction;exact W0.
 - destruct R0 as [(y0&->&[_ U0])|(X&H0&_)];[subst b0|subst z0;contradiction].
   exact (A (set_locals (locals s0) h1) _ _ _ (from_end _ _ _ _ _ C L0) W0 V1).
Qed.
