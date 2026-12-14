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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix PoolGate PoolBlock PoolGrow PoolRelease PoolReach PoolAll TableCode Terminal DispatchCount HeapFloor HeapMeter .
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

Lemma bind s key f xs vs p n m : cost f vs m->OPT_MMAP (eval s) xs=Some vs->m<=n->
 (forall v u,budget (Meter.later s key v u) p (n-m))->
 budget s (DecCall key One f xs p) n.
Proof.
 intros M A B R k v t C H E.
 destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs1&y&u&h&F&X&Y&J&->).
 rewrite A in F;injection F as <-. replace (k+n) with (k+m+(n-m)) by lia.
 exact (R y u (k+m) _ _ (from_end _ _ _ _ _ C X) (M _ _ _ _ C H X) J).
Qed.
Lemma reserve s key x p n m :m<2^64->gives s x (W m)->m<=n->
 (forall v u,budget (Meter.later s key v u) p (n-m))->
 budget s (DecCall key One HeapExact.addr [x] p) n.
Proof.
 intros B A. apply (bind _ _ _ _ _ _ _ _ (HeapMeter.priced m B)).
 cbn [OPT_MMAP]. unfold gives in A;now rewrite A.
Qed.
Lemma dec s key x a p n :gives s x a->budget (set_var key (V a) s) p n->
 budget s (Dec key One x p) n.
Proof.
 intros A M k v t C H E. destruct (LoopCases.scope _ _ _ _ _ _ _ _ A E) as (u&F&->).
 exact (M k _ _ C H F).
Qed.
Lemma pass s e p q n :Contract.test s e false->budget s q n->
 budget s (Seq (If e p Skip) q) n.
Proof.
 intros A M k v t C H E. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&G)];
 destruct (LoopCases.skip _ _ _ (Unpack.choice _ _ _ _ _ _ _ A Y)) as [Z ->];[discriminate Z|exact (M k _ _ C H G)].
Qed.
Lemma store s x y p n :(forall mem,budget (set_memory mem s) p n)->
 budget s (Seq (Store x y) p) n.
Proof.
 intros M k v t C H E. destruct (Unpack.separate _ _ _ _ _ E) as [[W [Y _]]|(u&[Y _]&G)];
 rewrite evaluate_unfold in Y;cbn [evaluate_body] in Y;
 repeat match type of Y with context[match ?o with _=>_ end]=>destruct o;try discriminate Y end.
 injection Y as <-. exact (M _ k _ _ C H G).
Qed.
Lemma done s x :budget s (panLang.Return x) 0.
Proof. intros k v t C H E. destruct (Unpack.leave _ _ _ _ E) as (z&_&_&->). rewrite N.add_0_r;exact H. Qed.
