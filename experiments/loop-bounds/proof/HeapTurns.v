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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix PoolGate PoolBlock PoolGrow PoolRelease PoolReach PoolAll TableCode Terminal DispatchCount HeapFloor HeapMeter HeapStep HeapTables HeapFresh HeapTx .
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
Import HeapTx.

Lemma first p q n :retains p n->guard [] q=true->retains (Seq p q) n.
Proof.
 intros M A s r t U E R k H. pose proof (Successor.next _ _ _ _ U (Seen.lhs _ _ _)) as V0.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&G&J)].
 - exact (M _ _ _ V0 Y R k H).
 - exact (HeapFloor.kept _ _ _ _ _ A (Successor.next _ _ _ _ U (Seen.rhs _ _ _ _ (proj1 G)))
     (M _ _ _ V0 G Logic.I k H) J).
Qed.
Lemma skip p n:retains p n->retains (Seq Skip p) n.
Proof.
 intros M s r t U E R. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&G&J)].
 - contradiction (W (proj1 (LoopCases.skip _ _ _ Y))).
 - destruct (LoopCases.skip _ _ _ G) as [_ ->].
   exact (M _ _ _ (Successor.next _ _ _ _ U (Seen.rhs _ _ _ _ (proj1 G))) J R).
Qed.
Lemma bind key sh f xs p n:allowed [] f xs=true ->retains p n->retains (DecCall key sh f xs p) n.
Proof.
 intros A Q s r t U [E H] O k D. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:V0;[|reject E].
 destruct (lookup_code _ _ _) as [[q [loc ret0]]|] eqn:B;[|reject E].
 destruct (clock s=?0) eqn:Z;[reject E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s loc) in E. destruct (evaluate (q,Meter.entry s loc)) as [z u] eqn:G.
 pose proof (Successor.next _ _ _ _ U (Seen.invokeLet _ _ _ _ _ _ _ _ _ _ V0 B Z)) as T.
 assert (J:env (false,k) [] s) by (split;[split;[exact D|discriminate]|intros y I;contradiction]).
 pose proof (PoolCheck.closed _ (PoolAll.all (false,k) ltac:(discriminate)) (clock s)) as M.
 pose proof (PoolFacts.pay _ _ _ _ _ _ _ _ _ _ _ _ M (N.le_refl _) (Seen.ok _ _ U) J A V0 B Z T G) as K.
 destruct z as [[| | | |v| | ]|];try solve [reject E|injection E as R D1;subst r t;contradiction].
 destruct (_ && _)%bool eqn:R;[|reject E].
 fold (Meter.later s key v u) in E. destruct (evaluate (p,Meter.later s key v u)) as [z t1] eqn:F.
 injection E as R1 D1;subst r t.
 exact (Q (Meter.later s key v u) _ _ (Successor.next _ _ _ _ U (Seen.resume _ _ _ _ _ _ _ _ _ _ _ _ V0 B Z G R))
    (conj F H) O k (proj1 (proj1 K))).
Qed.
Definition row := match DispatchCount.block with While _ p=>p|_=>Skip end.
Definition test := Cmp Less (ref (strlit "i")) (ref (strlit "ntx")).
Lemma block :DispatchCount.block=While test row.
Proof. reflexivity. Qed.
Theorem kept :retains row bytes.
Proof.
 cbn [row DispatchCount.block at_fn loops routine guestFn_execute_block panLang.body List.nth List.app].
 apply bind;[reflexivity|]. apply skip,first;[apply invoke|reflexivity].
Qed.
