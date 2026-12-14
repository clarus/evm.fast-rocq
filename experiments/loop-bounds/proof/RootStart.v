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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode RootPrefix StartResult Epilogue NoEvmErr DigitsScope SafeCall RootRollback PrologueCode OnlyEvm RootFlow RootPrologue .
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

Theorem action Q n s f r t:helpers Q n->before Q n->proper s->
 RootPrefix.saved (image s) f->Trap.relevant r->from s StartCode.prologue [] r t->
 RootFlow.post Q n (prepared Q n) f r (image t).
Proof.
 intros M A P H W (p&l&ret0&L&G&_). unfold lookup_code,StartCode.prologue in L;rewrite StartCode.code_frame_prologue in L.
 cbn [Witness.binding guestFn_frame_prologue] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p.
 exact (verified _ _ M (Meter.entry s l) f r t P (A _ _ H) W G).
Qed.
Theorem caught Q n:helpers Q n->before Q n->RootRollback.caught Q.
Proof.
 intros M A s f val t P H F. exact (action _ _ s f (Some (Exception exception val)) t M A P H eq_refl F eq_refl).
Qed.
Theorem successful Q n:helpers Q n->before Q n->StartResult.successful Q n.
Proof.
 intros M A s f val t P H E. exact (action _ _ s f (Some (panSem.Return val)) t M A P H Logic.I E).
Qed.
Definition rules Q n :=RootPrefix.preserved /\ before Q n /\ helpers Q n.
Theorem start Q n:FrameRefund.stable Q->Epilogue.rule Q->rules Q n->StartResult.rules Q n.
Proof.
 intros E H (U&A&B). split;[exact U|]. split;[exact (successful _ _ B A)|].
 exact (RootRollback.recover Q E H (caught _ _ B A)).
Qed.
Definition allowance n :=forall m f,RootPrefix.saved m f->weight m f<n.
Theorem wide:allowance (2^65+1).
Proof. intros m f H;pose proof (FrameChain.cap m f);lia. Qed.
Theorem gas n:(forall m f,RootPrefix.saved m f->FrameChain.gas m f+2<n)->allowance n.
Proof.
 intros A m f S. specialize (A _ _ S). unfold weight,flag. destruct (classical_dec _);lia.
Qed.
