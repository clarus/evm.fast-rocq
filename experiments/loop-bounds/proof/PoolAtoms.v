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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Syntax HeapFlow HeapTest Protected ScratchForty HeaderReturn HeapRoom HeapAddress.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts.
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

Definition atom p := match p with
 | Seq _ _|If _ _ _|While _ _|Dec _ _ _ _|Call _ _ _|DecCall _ _ _ _ _=>false
 | _=>true end.
Lemma atom_ok p ks wide k :atom p=true->guard ks p=true->holds wide k ks p.
Proof.
 intros A G s r t L U J [E H]. destruct p as
 [| |kind key expr|key prim exprs| | | | | | | | | | | | | | | | | ];try discriminate A.
 all:rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 all:try unfold sh_mem_load in E;try unfold sh_mem_store in E.
 all:try solve [
   repeat match type of E with context[match ?z with _=>_ end]=>destruct z end;
   injection E as R T;subst r t;try exact (done _ _ s _ J);
   split;[exact (proj1 J)|intro K;try contradiction;exact (proj2 J)]].
 all:try solve [
   repeat match type of E with context[match ?z with _=>_ end]=>destruct z end;
   injection E as R T;subst r t;try exact (done _ _ s _ J);
   apply done;apply PoolFacts.set;assumption].
 all:try solve [
   repeat match type of E with context[match ?z with _=>_ end]=>destruct z end;
   injection E as R T;subst r t;try exact (done _ _ s _ J);
   split;[exact (proj1 J)|intro K;try contradiction;apply (local wide _ _ s _ G (proj2 J))]].
 destruct v;[|discriminate G];cbn [guard] in G.
 repeat match type of E with context[match ?z with _=>_ end]=>destruct z end;
 injection E as R T;subst r t;try exact (done _ _ s _ J).
 all:split;[exact (proj1 J)|intro K;try contradiction].
 all: match goal with |-captured _ _ (set_ffi _ (set_var ?mk ?val ?st))=>exact (local wide _ mk st val G (proj2 J)) end.
Qed.
