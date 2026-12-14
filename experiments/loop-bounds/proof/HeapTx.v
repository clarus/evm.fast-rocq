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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix PoolGate PoolBlock PoolGrow PoolRelease PoolReach PoolAll TableCode Terminal DispatchCount HeapFloor HeapMeter HeapStep HeapTables HeapFresh .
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
Import HeapFloor.
Import HeapFloor.
Import HeapStep.
Import HeapTables.
Import HeapFresh.

Definition fresh_name := strlit "state_fresh_tx".
Definition process := strlit "process_transaction".
Definition proc := routine guestFn_process_transaction.
Definition fee s t n := forall k, above k s->above (k+n) t.
Lemma charged s t :proper s->run (FrameCode.issue fresh_name []) s None t->fee s t bytes.
Proof.
 intros C E k A.
 destruct (FrameCall.regular _ _ _ _ C E) as (vs&u&V0&(v&p&l&ret0&L&G&_)&->).
 unfold lookup_code,fresh_name in L;rewrite code_state_fresh_tx in L. cbn [binding guestFn_state_fresh_tx] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p.
 exact (fresh (Meter.entry s l) k v u C A G).
Qed.
Definition rest :=match proc with Seq _ q=>q|_=>Skip end.
Lemma protected :guard [] rest=true.
Proof. vm_compute;reflexivity. Qed.
Lemma paid s t v :live proc s->run proc s (Some (panSem.Return v)) t->fee s t bytes.
Proof.
 change proc with (Seq (FrameCode.issue fresh_name []) rest).
 intros U E k A. pose proof (Seen.ok _ _ U) as C.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (h&G&J).
 refine (HeapFloor.kept _ _ _ _ _ protected (Successor.next _ _ _ _ U (Seen.rhs _ _ _ _ (proj1 G))) _ J).
 exact (charged _ _ C G k A).
Qed.
Lemma ongoing p s r t:stays r->evaluate (p,s)=(r,t)->run p s r t.
Proof. intros M E. split;[exact E|destruct r as [[]|];try contradiction;split;discriminate]. Qed.
Definition retains p n:=forall s r t,live p s->run p s r t->stays r->fee s t n.
Lemma identification (args:list (panSem.v 64)) q loc ret0:lookup_code installed process args=Some (q,(loc,ret0))->q=proc.
Proof.
 intros B. unfold lookup_code,process in B. rewrite code_process_transaction in B.
 cbn [binding guestFn_process_transaction] in B. destruct (_ && _)%bool in B;[|discriminate B].
 injection B as R N V1;subst q;reflexivity.
Qed.
Local Opaque proc.
Lemma invoke xs :retains (FrameCode.issue process xs) bytes.
Proof.
 intros s r t U [E H] P. pose proof (Seen.ok _ _ U) as C.
 unfold FrameCode.issue in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:V0;[|reject E].
 destruct (lookup_code _ _ _) as [[q [loc ret0]]|] eqn:B;[|reject E].
 destruct (clock s=?0) eqn:Z;[reject E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s loc) in E. destruct (evaluate (q,Meter.entry s loc)) as [z u] eqn:G.
 pose proof (Successor.next _ _ _ _ U (Seen.invoke _ _ _ _ _ _ _ _ V0 B Z)) as T.
 rewrite (proj1 C) in B. rewrite (identification _ _ _ _ B) in G,T.
 destruct z as [[| | | |v| | ]|];try solve [reject E|injection E as R1 D;subst r t;contradiction].
 destruct (negb _) eqn:Y;[reject E|]. injection E as <- <-.
 exact (paid (Meter.entry s loc) u v T (conj G (Unpack.finished v))).
Qed.
