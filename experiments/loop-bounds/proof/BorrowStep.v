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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice HeaderReturn HeapRoom HeapAddress LastDigit.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush.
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
Import FrameFields Completion Unpack WordData Spine.
Implicit Types (g worldB:World) (f:funname) (R:WorldFlow.relation).
Import Borrow Spine SpineWrite.
Import Borrow Spine SpineWrite WordData.
Import BorrowWrite Borrow.
Import BorrowPush.

Definition condition := Octets.nz (strlit "go").
Definition step := match at_fn guestFn__rlp_validate_items_body 0 with While _ p=>p|_=>Skip end.
Definition loop := While condition step.
Lemma dec_keep key otherkey sh f args p : key<>otherkey->SafeWord.keeps key p->
 SafeWord.keeps key (DecCall otherkey sh f args p).
Proof.
 intros D M s t C [w W] E. destruct (BorrowWrite.after _ _ _ _ _ _ _ C E)
   as (v&u&h&(vs&_&B)&Y&H&->).
 set (g:=Meter.later s otherkey v u).
 assert (K:SafeWord.named key g) by (exists w;apply CellVars.later;[assumption|assumption]).
 destruct (M g _ (from_end _ _ _ _ _ C B) K H) as (x&X).
 exists x;apply FrameFields.save;assumption.
Qed.
Ltac derive :=
 first [apply SafeWord.constant;reflexivity|apply SafeWord.set|
        apply SafeWord.branch;derive|apply SafeWord.compose;derive|
        apply SafeWord.scope;[discriminate|derive]|apply dec_keep;[discriminate|derive]].
Ltac body := cbn [step at_fn Allowances.loops routine guestFn__rlp_validate_items_body panLang.body List.nth List.app].
Lemma leaves s t : proper s->run step s None t->known s->known t.
Proof.
 intros C E [X Y]. split.
 - assert (M:SafeWord.keeps top step) by (body;derive). exact (M _ _ C X E).
 - assert (M:SafeWord.keeps last step) by (body;derive). exact (M _ _ C Y E).
Qed.
Definition drops p := forall s t,proper s->known s->run p s None t->lower (image s) (image t).
Lemma stationary p : Stationary.silent p=true->drops p.
Proof.
 intros M s t C I E. pose proof (f_equal FrameFields.image (Stationary.test _ M _ _ _ E)) as H.
 change (image t=image s) in H. rewrite H. apply into,refl.
Qed.
Lemma choose e p q : drops p->drops q->drops (If e p q).
Proof.
 intros M A s t C I E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&H).
 destruct (negb _);[exact (M _ _ C I H)|exact (A _ _ C I H)].
Qed.
Lemma store key s v0 : key<>top->key<>last->known s ->known (set_var key v0 s).
Proof.
 intros A B [[w W] [x X]]. split;[exists w|exists x];(apply FrameFields.other;[congruence|assumption]).
Qed.
Lemma local key sh e p : key<>top->key<>last->drops p ->drops (Dec key sh e p).
Proof.
 intros D F M s t C I E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&H&->).
 exact (M (set_var key v s) _ C (store _ _ _ D F I) H).
Qed.
Lemma read key sh f args p : key<>top->key<>last->HeapTest.marked pure f=true->
 drops p ->drops (DecCall key sh f args p).
Proof.
 intros D A X M s t C I E. destruct (BorrowWrite.after _ _ _ _ _ _ _ C E) as
 (v&u&h&(vs&_&B)&Y&H&->).
 pose proof (Borrow.passed _ _ _ _ _ _ (Borrow.reads_ok _ X) C B) as J.
 change (lower (image s) (image h)). rewrite J.
 exact (M (Meter.later s key v u) _ (from_end _ _ _ _ _ C B)
    (store _ (set_locals (locals s) u) _ D A I) H).
Qed.
Lemma special e (b:exp 64) p : Stationary.silent p=true->
 drops (Dec next One e (If b push p)).
Proof.
 intros M s t C I E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as ([[w]| | ]&u&_&Y&H&->);try discriminate Y.
 set (g:=set_var next (V w) s).
 assert (K:known g) by (apply store;[discriminate|discriminate|exact I]).
 destruct (FrameFields.fork _ _ _ _ _ _ H) as (x&_&J). destruct (negb _).
 - refine (BorrowPush.take g u C K _ J). exists w;apply WordData.local.
 - exact (stationary p M g u C K J).
Qed.
Theorem down : drops step.
Proof.
 body. apply choose;[apply stationary;reflexivity|].
 apply read;[discriminate|discriminate|vm_compute;reflexivity|].
 apply local;[discriminate|discriminate|]. apply special;reflexivity.
Qed.
