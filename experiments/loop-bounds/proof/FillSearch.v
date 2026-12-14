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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence FillCode SafeWord FillStore.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
Import FrameFields WordData.
Implicit Types (e:exp 64) (i j k:N).
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (stk l:list (word 64)) (fuel:nat).
Import Spine.
Import SpineAlloc.
Import SpineWrite.
Implicit Types (ks:list varname) (strict:bool).
Import SpineStep.
Import SpineFlow.
Import SpinePush.
Import SpineLoop.
Import SpineBound.
Import TrieSilence.
Import FillCode.
Import SafeWord Spine.
Import FillStore.

Lemma protected p : motion unitUp top p=Some false->protects 48 p ->stays p.
Proof.
 intros M A s stk t L I E. pose proof (A _ _ L E) as B.
 exact (conj (stack_saved _ _ _ _ _ M I E B) (proj1 B)).
Qed.
Lemma compose p q : stays p->stays q->stays (Seq p q).
Proof.
 intros A B s stk t L I E. destruct (SpineStep.pair _ _ _ _ L E) as (Y&u&H&K&M).
 destruct (A _ _ _ Y I H) as [F G]. destruct (B _ _ _ K F M) as [N Z].
 split;[exact N|]. unfold same in *. congruence.
Qed.
Lemma split_path e p q : stays p->stays q->stays (If e p q).
Proof.
 intros A B s stk t L I E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&W&H).
 pose proof (Successor.next _ _ _ _ L (Seen.choice _ _ _ _ _ W)) as X.
 destruct (negb _);[exact (A _ _ _ X I H)|exact (B _ _ _ X I H)].
Qed.
Ltac intact :=
 first [apply SafeWord.no_writes;reflexivity|apply SafeWord.join;intact|
        apply SafeWord.invoke;apply TrieSilence.needs|
        apply SafeWord.unchanged;[SpineLoop.plain|intact]].
Lemma child_value : SafeWord.keeps child search.
Proof.
 cbn [search step encode at_fn Allowances.loops routine guestFn__node_rlp_fill panLang.body List.nth List.app].
 SafeWord.derive.
Qed.
Theorem search_ok : stays search.
Proof.
 cbn [search step encode at_fn Allowances.loops routine guestFn__node_rlp_fill panLang.body List.nth List.app].
 apply split_path.
 - apply split_path.
   + apply compose.
     * apply FillStore.known;intros s v H;injection H as <-;reflexivity.
     * apply protected;[reflexivity|apply SafeWord.preserved;intact].
   + apply protected;[reflexivity|apply SafeWord.preserved;intact].
 - apply split_path.
   + apply FillStore.declare;[discriminate|reflexivity|SafeWord.derive|apply SafeWord.preserved;intact].
   + apply protected;[reflexivity|apply SafeWord.preserved;intact].
Qed.
Definition names := [found;child;kind;nd].
Lemma options : disjoint->moves 48 true [child] pick.
Proof.
 intros P. apply SpineStep.branch.
 - unfold push,forward. apply SpinePush.added;[unfold pitch;lia|discriminate|vm_compute;intuition congruence|].
   do 2 (apply SpinePush.write;[unfold pitch;lia|lia|vm_compute;reflexivity|]).
   apply SpinePush.prefix;[reflexivity|vm_compute;reflexivity|apply deeper,P|apply SpinePush.done].
 - apply SpineLoop.consume;[reflexivity|apply closing,P].
Qed.
Lemma direction : disjoint->moves 48 true names (Seq search pick).
Proof.
 intros P s stk t L I K E. destruct (SpineStep.pair _ _ _ _ L E) as (Y&u&H&X&B).
 destruct (search_ok _ _ _ Y I H) as [U M].
 assert (A:named child s) by (apply K;unfold names;right;left;reflexivity).
 pose proof (child_value _ _ (Seen.ok _ _ Y) A H) as V.
 refine (set_post _ _ _ _ _ _ M (options P _ _ _ X U _ B)).
 intros x [J|J];[subst;exact V|contradiction].
Qed.
Theorem price : disjoint->moves 48 true [] step.
Proof.
 intros D. rewrite shape. unfold driver.
 do 4 (apply SpineStep.begin;[discriminate|vm_compute;intuition congruence|]).
 exact (direction D).
Qed.
Lemma no_break : Falls.plain step.
Proof.
 cbn [step encode at_fn Allowances.loops routine guestFn__node_rlp_fill panLang.body List.nth List.app].
 SpineLoop.plain.
Qed.
Theorem cap : disjoint ->limits 48 step (fun x n:N=>x+(x+n)).
Proof. intros D;exact (SpineBound.visit 48 _ no_break (price D)). Qed.
