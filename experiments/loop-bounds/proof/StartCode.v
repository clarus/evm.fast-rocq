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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO HeaderReturn HeapRoom HeapFlow HeapTest Protected Carried BlockCode Subfields.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose.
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


Lemma code_frame_start : FLOOKUP installed (strlit "frame_start")=binding guestFn_frame_start.
Proof. exact (eq_refl (binding guestFn_frame_start) <: FLOOKUP installed (strlit "frame_start")=binding guestFn_frame_start). Qed.
Lemma code_frame_prologue : FLOOKUP installed (strlit "frame_prologue")=binding guestFn_frame_prologue.
Proof. exact (eq_refl (binding guestFn_frame_prologue) <: FLOOKUP installed (strlit "frame_prologue")=binding guestFn_frame_prologue). Qed.
Lemma code_state_snapshot : FLOOKUP installed (strlit "state_snapshot")=binding guestFn_state_snapshot.
Proof. exact (eq_refl (binding guestFn_state_snapshot) <: FLOOKUP installed (strlit "state_snapshot")=binding guestFn_state_snapshot). Qed.
Definition launch :=strlit "frame_start".
Definition prologue :=strlit "frame_prologue".
Definition make_snapshot :=strlit "state_snapshot".
Definition init :=strlit "depth0_prepare".
Definition snapshot :=strlit "snapshot".
Definition before :=strlit "prep_snapshot".
Definition reserve :=strlit "prep_reservoir".
Definition perr :=strlit "perr".
Definition parent_cont :=strlit "parent_cont".
Definition err :=strlit "err".
Definition maybe := Call (Some (Some (Local,done),Some (exception,(err,issue handler [ref err])))) prologue [].
Definition signal :=If (nz (ref done)) (FrameStore.put cc 32 (lit 1)) Skip.
Definition ready :=Seq signal (panLang.Return (lit 0)).
Definition start :=Dec err One (lit 0) (Dec done One (lit 0) (Seq maybe ready)).
Lemma start_code :routine guestFn_frame_start=start.
Proof. reflexivity. Qed.
Definition depth :=SpineWrite.cell msg 128.
Definition guard :=If (Cmp Lower (lit 1024) depth) (Raise exception (lit 7)) Skip.
Definition end_call :=Seq (issue RootVisits.dispatch []) (panLang.Return (ref child)).
Definition run_now :=Seq (issue launch []) end_call.
Definition saved :=Seq (FrameStore.put cc 24 (ref snapshot)) run_now.
Definition second :=DecCall snapshot One make_snapshot [] saved.
Definition extract p := match p with
 | Seq _ q |Dec _ _ _ q|DecCall _ _ _ _ q=>q
 | _=>Skip end.
Definition init_if :=match extract (extract (extract (extract (extract (extract RootVisits.caller))))) with
 | Seq p _=>p | _=>Skip end.
Definition recovery :=match init_if with
 | If _ (DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Call (Some (_,Some (_,(_,p)))) _ _)))) _=>p
 | _=>Skip end.
Definition trial :=Call (Some (None,Some (exception,(perr,recovery)))) init [].
Definition initialize := DecCall before One make_snapshot []
 (Dec reserve One (SpineWrite.cell msg 48) (Dec perr One (lit 0) trial)).
Definition prep :=If (eq0 depth) initialize Skip.
Definition after_open :=Seq Skip (Seq prep (Seq Skip second)).
Definition create :=DecCall child One OpenCode.name [ref msg;lit 0] after_open.
Definition scope :=Dec parent One (Var Global ev) (Dec parent_cont One (Var Global cc) create).
Lemma exact :RootVisits.caller=Seq guard (Seq Skip scope).
Proof. reflexivity. Qed.
Lemma no_call :CallSites.absent RootVisits.dispatch prep=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Definition snap :=panLang.Return (Var Global (strlit "journal_n")):prog 64.
Lemma snap_code :routine guestFn_state_snapshot=snap.
Proof. reflexivity. Qed.
