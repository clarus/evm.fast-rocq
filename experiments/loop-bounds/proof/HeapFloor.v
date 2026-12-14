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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix PoolGate PoolBlock PoolGrow PoolRelease PoolReach PoolAll TableCode Terminal DispatchCount .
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
Implicit Types (key otherkey:varname) (ks:list varname) (wide:bool*N) (e:exp 64) (i j k:N) (f:funname).
Import PoolRule.
Implicit Types (xs:list (exp 64)) (vs:list (v 64)) (kind:varkind).
Import PoolFacts.

Import PoolCheck.

Import PoolPrefix.
Import PoolGate.
Import PoolBlock.
Import PoolGrow.
Import PoolRelease.
Import PoolAll.
Implicit Types (n m d:N).

Definition above n s:=heap_ok (false,n) s.
Definition level s:=match FLOOKUP (globals s) heap with Some (Val (Word w))=>w2n w|_=>0 end.
Lemma known s w:HeapExact.heap s w->level s=w2n w.
Proof. unfold HeapExact.heap,ScratchArena.here,level,heap. intros H;rewrite H;reflexivity. Qed.
Lemma span n s:above n s->n<=level s<=PoolRule.line.
Proof. intros (w&A&[B _]);rewrite (known _ _ A);exact B. Qed.
Lemma own n s:above n s->above (level s) s.
Proof. intros (w&A&[[B C] D]);rewrite (known _ _ A);exists w;split;[exact A|split;[split;[reflexivity|exact C]|exact D]]. Qed.
Lemma weaker n m s :above m s ->n<=m->above n s.
Proof.
 intros (w&A&[[B C] D]) H. exists w;split;[exact A|split;[split;[eapply N.le_trans;eassumption|exact C]|exact D]].
Qed.
Lemma regular p s:PoolReach.ordinary p->live p s->above Mapped.lo s.
Proof. apply PoolAll.heap_integrity. Qed.
Theorem kept p s r t n :guard [] p=true->live p s->above n s->run p s r t->above n t.
Proof.
 intros H L A E. pose proof (PoolAll.all (false,n) ltac:(discriminate)) as P.
 refine (proj1 (proj1 (PoolCheck.sound (false,n) (clock s) (PoolCheck.closed _ P _) p [] H
   s r t (N.le_refl _) L _ E))). split;[split;[exact A|discriminate]|intros key I;contradiction].
Qed.
Definition budget s p n :=forall k v t,proper s->above k s->run p s (Some (panSem.Return v)) t->above (k+n) t.
Definition cost f vs n:=forall s k v t,proper s->above k s->from s f vs (Some (panSem.Return v)) t->above (k+n) t.
Lemma pay s p k v t n :budget s p n->proper s->above k s->run p s (Some (panSem.Return v)) t->above (k+n) t.
Proof. intros M;apply M. Qed.
