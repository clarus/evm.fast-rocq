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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode BorrowWrite CreateCatch RootPrefix.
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


Import StartCode.


Definition started K :=forall s f t,proper s->RootPrefix.saved (image s) f->
 FrameCall.returns s launch [] t->K (image t).
Definition goal K :=CallSites.require RootVisits.dispatch K.
Lemma run_ok K s f :started K->proper s->RootPrefix.saved (image s) f->goal K run_now s.
Proof.
 intros M C H. split;[split;[discriminate|exact Logic.I]|intros t E].
 destruct (FrameCall.regular _ _ _ _ C E) as (vs&u&G&F&->).
 injection G as <-. split;[split;[intros _;exact (M _ _ _ C H F)|exact Logic.I]|intros;exact Logic.I].
Qed.
Lemma store_ok K s f :ScalarGlobal.held (strlit "journal_n") (image s)->started K->RootPrefix.preserved->proper s->RootPrefix.prepared f (image s)->
 goal K second s.
Proof.
 intros [z0 Z] M A C H. split;[discriminate|]. intros vs v u V0 G.
 pose proof (RootPrefix.snapshot_ok _ _ _ _ G) as T.
 set (s0:=Meter.later s snapshot v u).
 assert (P:proper s0) by exact (from_end s _ _ _ _ C G).
 assert (D:image s0=image s) by exact T.
 split;[exact Logic.I|]. intros t E.
 assert (Y:ptr (image s0) cc (cont f)) by (rewrite D;exact (proj2 (proj1 (RootPrefix.same _ _ A H)))).
 destruct (FrameStore.store _ _ _ _ _ _ _ Y E) as (x&X&J).
 change (eval s0 (ref snapshot)=Some x) in X.
 assert (W:eval s0 (ref snapshot)=Some v).
 { cbn [s0 Meter.later eval ref set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence. }
 rewrite W in X;injection X as <-.
 assert (exists w,v=V w) as (w&U).
 { destruct G as (p&l&ret0&L&B&_). unfold lookup_code,make_snapshot in L. rewrite code_state_snapshot in L.
   cbn [Witness.binding guestFn_state_snapshot] in L.
   destruct (_ && _)%bool;[|discriminate L]. injection L as J1 J2 J3;subst p l ret0.
   match type of B with run _ ?h _ _ =>
    destruct (LoopCases.ret (Var Global (strlit "journal_n")) h _ _ _ Z B) as [R _];injection R as ->;exists z0;reflexivity end. }
 apply (run_ok _ _ f M (outcome_ok _ _ _ _ P E)). exists (image s),w.
 split;[exact H|]. rewrite (proj1 (proj2 (J w U))),D;reflexivity.
Qed.


Definition journal :=strlit "journal_n".
Lemma journal_initial :ScalarGlobal.marked journal guestAst false=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma prepare K s f :ScalarGlobal.held journal (image s)->started K->RootPrefix.preserved->
 proper s->RootPrefix.opened (image s) f->goal K after_open s.
Proof.
 intros U M A C B.
 split;[exact Logic.I|intros t1 E1]. destruct (LoopCases.skip _ _ _ E1) as [_ ->].
 split;[exact (CallSites.quiet _ _ _ no_call s)|intros t2 E2].
 split;[exact Logic.I|intros t3 E3]. destruct (LoopCases.skip _ _ _ E3) as [_ ->].
 exact (store_ok _ _ f (ScalarGlobal.after _ _ _ _ _ U (proj1 E2)) M A
  (outcome_ok _ _ _ _ C E2) (RootPrefix.taken _ _ _ C B E2)).
Qed.
Lemma call K s (v w:panSem.v 64) :started K->RootPrefix.preserved->live RootVisits.caller s->
 goal K create (set_var parent_cont w (set_var OpenCode.parent v s)).
Proof.
 intros M A L. split;[discriminate|]. intros vs x u F G.
 set (s0:=set_var parent_cont w (set_var OpenCode.parent v s)) in *.
 cbn [OPT_MMAP] in F. destruct (eval s0 (ref OpenCode.msg)) as [arg|] eqn:Y;[|discriminate F].
 injection F as <-. assert (C:proper s0) by exact (Seen.ok _ _ L).
 assert (B:globals_ok (image s0)).
 { split;[exact (ScalarGlobal.reachable _ _ _ (proj2 ScalarGlobal.names) L)|
           exact (ScalarGlobal.reachable _ _ _ (proj1 ScalarGlobal.names) L)]. }
 destruct (FrameOpen.root s0 arg _ _ C B G) as (f&->&D).
 assert (U:ScalarGlobal.held journal (image u)).
 { exact (ScalarGlobal.returned _ s0 _ _ _ _ (ScalarGlobal.reachable _ _ _ journal_initial L) G). }
 refine (prepare _ (Meter.later s0 OpenCode.child (V (exec f)) u) f U M A
    (from_end s0 _ _ _ _ C G) _).
 exists s,arg,u;split;[exact L|split;[|split;[exact G|split;[reflexivity|exact D]]]].
 change (FLOOKUP (locals s0) OpenCode.msg=Some arg) in Y.
 cbn [s0 set_var set_locals locals] in Y. rewrite !FLOOKUP_UPDATE in Y.
 repeat destruct (decide _);try discriminate;exact Y.
Qed.
Theorem run K :started K->RootPrefix.preserved->CallSites.checked RootVisits.dispatch K RootVisits.caller.
Proof.
 intros M A s L. rewrite StartCode.exact.
 split;[exact (CallSites.quiet _ K guard eq_refl s)|intros t E].
 destruct (FrameFields.fork _ _ _ _ _ _ E) as (x&_&U). destruct (negb _).
 - exfalso;exact (Terminal.no (Raise exception (lit 7)) eq_refl _ _ (Seen.ok _ _ L) U).
 - destruct (LoopCases.skip _ _ _ U) as [_ ->]. split;[exact Logic.I|intros u H].
   destruct (LoopCases.skip _ _ _ H) as [_ ->].
   intros v _ _ w _ _. exact (call _ _ v w M A L).
Qed.
