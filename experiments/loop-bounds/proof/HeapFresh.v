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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix PoolGate PoolBlock PoolGrow PoolRelease PoolReach PoolAll TableCode Terminal DispatchCount HeapFloor HeapMeter HeapStep HeapTables .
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

Lemma set_ok kind key s v n :open_key [] kind key=true->above n s->above n (set_kvar kind key v s).
Proof.
 intros M A. refine (proj1 (proj1 (PoolFacts.set [] (false,n) key kind s v _ M))).
 split;[split;[exact A|discriminate]|intros y I;contradiction].
Qed.
Definition write kind key f xs := Call (Some (Some (kind,key),None)) f xs :prog 64.
Lemma apply_write s kind key f xs vs p n m : cost f vs m->OPT_MMAP (eval s) xs=Some vs->
 open_key [] kind key=true->m<=n->
 (forall v u,budget (set_kvar kind key v (set_locals (locals s) u)) p (n-m))->
 budget s (Seq (write kind key f xs) p) n.
Proof.
 intros M A K B R k v t C H E.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (h&G&J).
 destruct (Unpack.direct (Some (Some (kind,key))) f xs _ _ _ C G)
  as (u&z&(vs1&F&X)&[(y&->&_&->)|(S&D&_)]).
 - rewrite A in F;injection F as <-. replace (k+n) with (k+m+(n-m)) by lia.
   specialize (M _ _ _ _ C H X). refine (R y u (k+m) _ _ _ _ J).
   + destruct kind;exact (from_end _ _ _ _ _ C X).
   + apply set_ok;[exact K|exact M].
 - subst z;contradiction.
Qed.
Lemma last s :budget s (Seq (Assign Global (strlit "journal_n") (lit 0)) (panLang.Return (lit 0))) 0.
Proof.
 intros k v t C H E. rewrite N.add_0_r.
 apply (PoolBlock.still (false,k) s t);[|exact H].
 exact (PoolBlock.set (strlit "journal_n") _ _ ltac:(discriminate) _ _ _ C E).
Qed.
Definition bytes:=22000.
Theorem fresh s:budget s (routine guestFn_state_fresh_tx) bytes.
Proof.
 cbn [routine guestFn_state_fresh_tx panLang.body].
 eapply (apply_write _ _ _ _ _ _ _ _ _ (HeapMeter.priced 72 ltac:(lia)));
 [reflexivity|reflexivity|vm_compute;discriminate|intros ? ?].
 apply HeapStep.store;intros ?.
 eapply (HeapStep.bind _ _ _ _ _ _ _ _ table20_64);
 [reflexivity|vm_compute;discriminate|intros ? ?].
 apply HeapStep.store;intros ?.
 eapply (apply_write _ _ _ _ _ _ _ _ _ table20_64);
 [reflexivity|reflexivity|vm_compute;congruence|intros ? ?].
 apply HeapStep.store;intros ?.
 eapply (apply_write _ _ _ _ _ _ _ _ _ table52_64);
 [reflexivity|reflexivity|vm_compute;congruence|intros ? ?].
 apply HeapStep.store;intros ?.
 eapply (apply_write _ _ _ _ _ _ _ _ _ table20_16);
 [reflexivity|reflexivity|vm_compute;congruence|intros ? ?].
 apply HeapStep.store;intros ?.
 eapply (apply_write _ _ _ _ _ _ _ _ _ table52_16);
 [reflexivity|reflexivity|vm_compute;congruence|intros ? ?].
 apply HeapStep.store;intros ?.
 eapply (apply_write _ _ _ _ _ _ _ _ _ table32_16);
 [reflexivity|reflexivity|vm_compute;congruence|intros ? ?].
 apply HeapStep.store;intros ?.
 eapply (apply_write _ _ _ _ _ _ _ _ _ table20_16);
 [reflexivity|reflexivity|vm_compute;congruence|intros ? ?].
 apply HeapStep.store;intros ?.
 eapply (apply_write _ _ _ _ _ _ _ _ _ table52_16);
 [reflexivity|reflexivity|vm_compute;congruence|intros ? ?].
 apply HeapStep.store;intros ?. apply last.
Qed.
Local Transparent installed.
Lemma code_state_fresh_tx : FLOOKUP installed (strlit "state_fresh_tx")=binding guestFn_state_fresh_tx.
Proof. exact (eq_refl (binding guestFn_state_fresh_tx) <: FLOOKUP installed (strlit "state_fresh_tx")=binding guestFn_state_fresh_tx). Qed.
Lemma code_process_transaction : FLOOKUP installed (strlit "process_transaction")=binding guestFn_process_transaction.
Proof. exact (eq_refl (binding guestFn_process_transaction) <: FLOOKUP installed (strlit "process_transaction")=binding guestFn_process_transaction). Qed.
Local Opaque installed.
