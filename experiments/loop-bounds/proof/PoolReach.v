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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Syntax HeapFlow HeapTest Protected ScratchForty HeaderReturn HeapRoom HeapAddress BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
From InitE.InitE Require Import Parameters.
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (ks:list varname) (wide:bool) (e:exp 64) (i j k:N) (f:funname).
Import PoolRule.
Implicit Types (xs:list (exp 64)) (vs:list (v 64)) (kind:varkind).
Import PoolFacts.

Import PoolCheck.

Import PoolPrefix.

Definition prefix wide p s := (p=Reduced.entry /\ base_addr s=W sourceBase) \/ p=PoolStart.init \/ checked (wide,Mapped.lo) p s.
Lemma first wide s q t : live Reduced.entry s->base_addr s=W sourceBase ->
 edge Reduced.entry s q t->prefix wide q t.
Proof.
 intros U A E. pose proof (Seen.ok _ _ U) as C.
 rewrite PoolStart.form in E. inversion E;subst.
 - right;left;reflexivity.
 - right;right;right;exists [];split;[exact PoolStart.checked|].
   apply (PoolStart.start s _ wide C A);split;[assumption|exact Completion.normal].
Qed.
Lemma after wide s q t :live PoolStart.init s->edge PoolStart.init s q t->checked (wide,Mapped.lo) q t.
Proof.
 intros U E. pose proof (Seen.ok _ _ U) as C. unfold PoolStart.init,FrameCode.issue in E. inversion E;subst.
 match goal with D:lookup_code _ _ _ =_ |- _ =>
  rewrite (proj1 C) in D;unfold lookup_code,reset in D;rewrite PoolStart.code_mem_init in D;
  cbn [binding guestFn_mem_init] in D;destruct (_ && _)%bool;[|discriminate D];
  injection D as R L M;subst q;left;reflexivity end.
Qed.
Theorem reachable wide p s :primitives (wide,Mapped.lo)->visited p s ->prefix wide p s.
Proof.
 intros M H. induction H as [inp s k o e0 G P C F|p s x t H IH E].
 - left;split;[reflexivity|exact (PoolStart.known _ _ P)].
 - pose proof (Successor.accessible _ _ H) as U.
   destruct IH as [[-> A]|[->|Y]].
   + exact (first _ _ _ _ U A E).
   + right;right;exact (after _ _ _ _ U E).
   + right;right;exact (step _ _ _ _ _ M U Y E).
Qed.
Definition ordinary p := p<>Reduced.entry /\ p<>PoolStart.init /\ quiet p=false.
Theorem every wide p s :primitives (wide,Mapped.lo)->ordinary p->live p s ->inv (wide,Mapped.lo) s.
Proof.
 intros M [A [B C]] U. destruct (reachable wide _ _ M (proj1 U)) as [[H _]|[H|[Y|(ks&G&J)]]];try contradiction;[congruence|exact (proj1 J)].
Qed.
Lemma witness :ordinary WitnessStep.owner.
Proof. split;[unfold Reduced.entry,WitnessStep.owner;discriminate|split;[discriminate|reflexivity]]. Qed.
Theorem entry :primitives (true,Mapped.lo)->WitnessBound.initial.
Proof. intros M s U. exact (PoolRule.ready s (every true _ _ M witness U)). Qed.
