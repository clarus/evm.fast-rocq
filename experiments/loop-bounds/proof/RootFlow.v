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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode RootPrefix StartResult Epilogue NoEvmErr DigitsScope SafeCall RootRollback PrologueCode OnlyEvm .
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

(** Intra-procedural postconditions. The exceptional path keeps the
    identity of the root. A precompile can end execution immediately. *)
Section Paths.
Variable Q:World->list Pair->Prop.
Variable n:N.
Definition post (next:Pair->World->Prop) f r m:=match r with
 | None=>next f m
 | Some (panSem.Exception id _)=>id=FrameCode.exception->joined Q m f
 | Some (panSem.Return val)=>StartResult.result Q n m val
 | _=>True end.
Definition path next p:=forall s f r t,proper s->prepared Q n f (image s)->Trap.relevant r->
 Completion.run p s r t->post next f r (image t).
Implicit Types (next:Pair->World->Prop) (es:list (exp 64)).
Lemma sequence next p q:path (prepared Q n) p->path next q->path next (Seq p q).
Proof.
 intros M A s f r t P H W E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[B U]|(h&U&V0)].
 - specialize (M _ _ _ _ P H W U). destruct r;[exact M|contradiction].
 - exact (A _ _ _ _ (outcome_ok _ _ _ _ P U) (M _ _ None _ P H Logic.I U) W V0).
Qed.
Lemma choose next e p q:path next p->path next q->path next (If e p q).
Proof.
 intros M A s f r t P H W E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&U).
 destruct (negb _);[exact (M _ _ _ _ P H W U)|exact (A _ _ _ _ P H W U)].
Qed.
Lemma dec next key sh e p:path next p->path next (Dec key sh e p).
Proof.
 intros M s f r t P H W E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&J&->).
 exact (M (set_var key v s) _ _ _ P H W J).
Qed.
Lemma bind next key sh id es p:List.In id list0->HeapTest.marked calls id=true->
 path next p->path next (DecCall key sh id es p).
Proof.
 intros M A B s f r t P H W E.
 destruct (SafeCall.exposed _ _ _ _ _ _ _ _ (PrologueCode.known _ M) P W E) as (vs&v&u&h&V0&F&_&J&->).
 rewrite (no_writes _ _ _ _ _ A P F) in H.
 exact (B (Meter.later s key v u) _ _ _ (from_end s _ _ _ _ P F) H W J).
Qed.
Lemma skip:path (prepared Q n) Skip.
Proof. intros s f r t P H W E. destruct (LoopCases.skip _ _ _ E) as [-> ->]. exact H. Qed.
Lemma call id es:NoEvmErr.safe id->preserve Q n id->
 path (prepared Q n) (FrameCode.issue id es).
Proof.
 intros M A s f r t P H W E.
 destruct (Unpack.direct (Some None) _ _ _ _ _ P E) as (u&z0&(vs&G&F)&K).
 destruct K as [(v&->&[-> ->])|(X&<-&_)].
 - exact (A s vs u f P H (ex_intro _ v F)).
 - destruct (NoEvmErr.returns_only _ _ _ _ _ M P W F) as (v&->);contradiction.
Qed.
Lemma leave:path (prepared Q n) (panLang.Return (lit 0)).
Proof.
 intros s f r t P [[C X] [D B]] W E. destruct (LoopCases.ret _ _ _ _ _ (lit_ok s 0) E) as [-> ->].
 split;[intros _;exists f;auto|]. intros w H M. injection H as <-;contradiction.
Qed.
End Paths.
