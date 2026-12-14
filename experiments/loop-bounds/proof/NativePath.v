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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode RootPrefix StartResult Epilogue NoEvmErr DigitsScope SafeCall RootRollback PrologueCode OnlyEvm RootFlow RootPrologue RootStart CoreWrites ChargeGas .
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

Definition valid f m:=chain m f [] /\ RootClose.zero m.
Definition post Q out f r m:=match r with
 | None=>out f m
 | Some (panSem.Exception id _)=>id=FrameCode.exception->joined Q m f
 | Some (panSem.Return _) =>PrologueCode.settled m
 | _=>True end.
Definition path Q (pre:Pair->World->Prop) out p:=forall s f r t,proper s->pre f (image s)->Trap.relevant r->
 Completion.run p s r t->post Q out f r (image t).
Implicit Types (pre:Pair->World->Prop).
Lemma program Q n id fn:FLOOKUP installed id=Witness.binding fn->
 path Q (prepared Q n) valid (routine fn)->native Q n id.
Proof.
 intros M A s vs t f P H. split.
 - intros (val&p&l&ret0&L&G&_). unfold lookup_code in L;rewrite M in L.
   destruct fn;try discriminate L. unfold Witness.binding in L.
   destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p.
   exact (A (Meter.entry s l) f (Some (panSem.Return val)) t P H Logic.I G).
 - intros err (p&l&ret0&L&G&_). unfold lookup_code in L;rewrite M in L.
   destruct fn;try discriminate L. unfold Witness.binding in L.
   destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p.
   exact (A (Meter.entry s l) f (Some (panSem.Exception exception err)) t P H eq_refl G eq_refl).
Qed.
Lemma dec Q pre out key sh e p:path Q pre out p->path Q pre out (Dec key sh e p).
Proof.
 intros M s f r t P H W E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&J&->).
 exact (M (set_var key v s) _ _ _ P H W J).
Qed.
Lemma bind Q pre out key sh id es p:HeapTest.marked SafeCall.simple id=true->
 HeapTest.marked SafeCall.callset id=true->
 path Q pre out p->path Q pre out (DecCall key sh id es p).
Proof.
 intros M A B s f r t P H W E.
 destruct (SafeCall.exposed _ _ _ _ _ _ _ _ (SafeCall.known _ A) P W E) as (vs&v&u&h&V0&F&_&J&->).
 rewrite (SafeCall.silent _ _ _ _ _ M P F) in H.
 exact (B (Meter.later s key v u) _ _ _ (from_end s _ _ _ _ P F) H W J).
Qed.
Lemma seq Q pre out p q (middle:Pair->World->Prop):
 path Q pre middle p->path Q middle out q->path Q pre out (Seq p q).
Proof.
 intros M A s f r t P H W E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[B U]|(h&U&V0)].
 - specialize (M _ _ _ _ P H W U). destruct r;[exact M|contradiction].
 - exact (A _ _ _ _ (outcome_ok _ _ _ _ P U) (M _ _ None _ P H Logic.I U) W V0).
Qed.
Lemma ret Q out e:path Q valid out (panLang.Return e).
Proof.
 intros s f r t P H W E. destruct (Unpack.leave _ _ _ _ E) as (v&_&->&->).
 exists f;exact H.
Qed.
Lemma change f m i x:valid f m->i<280->i<>160->valid f (write m (exec f) i x).
Proof.
 intros [C [a0 [A B]]] J N. split;[exact (proj1 (CoreWrites.holds _ _ _ _ _ C J))|].
 assert (Y:a0=exec f) by exact (ArenaOrder.determined _ _ _ _ A (proj1 (proj1 C))).
 subst a0. exists (exec f);split;[exact A|rewrite FrameStore.elsewhere by lia;exact B].
Qed.
