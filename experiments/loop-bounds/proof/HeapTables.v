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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix PoolGate PoolBlock PoolGrow PoolRelease PoolReach PoolAll TableCode Terminal DispatchCount HeapFloor HeapMeter HeapStep .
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

Definition table :=strlit "htab_new".
Ltac pay_alloc n :=
 eapply (HeapStep.reserve _ _ _ _ _ n);[vm_compute;reflexivity|reflexivity|vm_compute;congruence|intros ? ?].
Ltac table_cost stride cap :=
 intros s k v t C A (p&l&ret0&L&E&T);
 unfold lookup_code,table in L;rewrite TableCode.code_htab_new in L;
 cbn [binding guestFn_htab_new] in L;destruct (_ && _)%bool in L;[|discriminate L];
 injection L as X I R;subst p l ret0;
 match type of E with run _ ?u _ _ =>
 refine (HeapFloor.pay u _ k v t _ _ C A E) end;
 pay_alloc 88;
 apply (HeapStep.dec _ _ _ (W stride));[reflexivity|];
 apply (HeapStep.dec _ _ _ (W cap));[reflexivity|];
 apply HeapStep.pass;[reflexivity|];
 do 4 (apply HeapStep.store;intros ?); pay_alloc ((cap+1)*stride);
 do 1 (apply HeapStep.store;intros ?); pay_alloc ((cap+1)*32);
 do 1 (apply HeapStep.store;intros ?); pay_alloc ((cap+1)*8);
 do 5 (apply HeapStep.store;intros ?); apply HeapStep.done.
Theorem table20_64 :cost table [V (W 20);V (W 64)] 4248.
Proof. table_cost 24 64. Qed.
Theorem table52_64 :cost table [V (W 52);V (W 64)] 6328.
Proof. table_cost 56 64. Qed.
Theorem table20_16 :cost table [V (W 20);V (W 16)] 1176.
Proof. table_cost 24 16. Qed.
Theorem table52_16 :cost table [V (W 52);V (W 16)] 1720.
Proof. table_cost 56 16. Qed.
Theorem table32_16 :cost table [V (W 32);V (W 16)] 1312.
Proof. table_cost 32 16. Qed.
