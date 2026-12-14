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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO HeaderReturn HeapRoom HeapFlow HeapTest Protected Carried BlockCode Subfields .
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode RootPrefix StartResult Epilogue NoEvmErr DigitsScope SafeCall RootRollback PrologueCode OnlyEvm RootFlow RootPrologue RootStart CoreWrites ChargeGas NativePath NativeDebit.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Import Lexical.
Import LexicalScan.
Import FrameCode FrameFields FrameChain FrameStore FrameCall Completion.
Implicit Types (m:World) (f g:Pair) (fs:list Pair) (Q:World->list Pair->Prop) (K:World->Prop).
Implicit Types (n k i j:N) (x y:word 64).



From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields WordData.
Implicit Types (key:varname) (vs:list (v 64)) (id:funname).
Import ArenaOrder.


Import NewPointer.


Import OpenCode.

Import FrameCode FrameFields Completion FrameCall FrameCode.

Import FrameCode FrameStore FrameFields WordData FrameChain FrameCall.
Implicit Types (val:panSem.v 64) (flag:option (panSem.result 64)) (otherworld:World) (arg:exp 64).
Import RootRollback.
Import PrologueCode.
Import RootFlow.
Import RootPrologue.
Import ChargeGas.
Implicit Types (es:list (exp 64)) (out:Pair->World->Prop).
Import NativePath.

Definition id4:=strlit "pre_identity".
Lemma code:FLOOKUP installed id4=Witness.binding guestFn_pre_identity.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_pre_identity)). Qed.
Lemma output Q e key x s f r t:valid f (image s)->has key x s->
 Completion.run (Seq (put ev 120 (panLang.Load One e))
   (Seq (put ev 128 (ref key)) (panLang.Return (lit 0)))) s r t->
 post Q valid f r (image t).
Proof.
 intros M A E.
 destruct (FrameStore.next_put s ev 120 _ _ _ _ _ (proj1 (proj1 (proj1 M))) (atom_load _ _) E)
   as (u&w0&_&U&L&J).
 assert (K:valid f (image u)) by (rewrite U;apply NativePath.change;[exact M|lia|lia]).
 destruct (FrameStore.saved u ev 128 _ _ _ _ _ _ (proj1 (proj1 (proj1 K)))
  (WordData.var _ _ _ (CellVars.read_set s u _ _ A L)) J) as (h&B&_&G).
 destruct (Unpack.leave _ _ _ _ G) as (v&_&->&->).
 change (settled (image h)). rewrite B;exists f. apply NativePath.change;[exact K|lia|lia].
Qed.
Theorem checked Q n:native Q n id4.
Proof.
 apply (NativePath.program _ _ _ _ code).
 cbn [routine guestFn_pre_identity panLang.body]. apply NativePath.dec.
 intros s f r t P H W E.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&V0&_&J&->).
 destruct (FrameStore.atom_load _ _ _ V0) as [x ->].
 assert (P0:proper (set_var (strlit "n") (V x) s)) by exact P.
 destruct (SafeCall.exposed _ _ _ _ _ _ _ _ (SafeCall.known (strlit "words_of") eq_refl) P0 W J)
  as (vs&val&b0&h&_&F&_&T&->).
 pose proof (SafeCall.silent (strlit "words_of") _ _ _ _ eq_refl P0 F) as A.
 refine (NativeDebit.step Q n _ _ (Meter.later _ (strlit "w") val b0) f r _ (from_end _ _ _ _ _ P0 F) _ W T _).
 - change (prepared Q n f (image b0)). rewrite <-A. exact H.
 - intros y0 _ M L Y. refine (output Q _ _ x _ _ _ _ M _ Y).
   eapply CellVars.read_set;[|exact L]. apply CellVars.later;[discriminate|apply WordData.local].
Qed.
