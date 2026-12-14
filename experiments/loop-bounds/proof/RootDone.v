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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback.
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
Import FrameCode FrameFields FrameChain FrameStore Completion FrameCall FrameCode.
Implicit Types (m:World) (f g:Pair) (fs:list Pair) (Q:World->list Pair->Prop) (K:World->Prop).
Implicit Types (n k i j:N) (x y:word 64).



From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields WordData.
Implicit Types (key:varname) (vs:list (v 64)) (id:funname).
Import ArenaOrder.


Import NewPointer.


Import OpenCode.

Import FrameCode FrameFields Completion FrameCall FrameCode.

Definition marked m :=exists a,ptr m cc a /\ read m a 32=W 1.
Definition remains m :=forall s t,proper s->image s=m->FrameCall.returns s epi [] t->~subframe (image t).
Definition closed m :=marked m /\ remains m.
Definition guard Q n m :=RootVisits.initial Q n m \/ closed m.
Lemma short s t :proper s->closed (image s)->run finalize s None t->has go (W 0) t.
Proof.
 intros P [_ M] E. destruct (FrameStep.pair _ _ _ _ E) as (u&B&G).
 destruct (LoopCases.skip _ _ _ B) as [_ ->].
 destruct (FrameStep.pair _ _ _ _ G) as (h&C&D).
 destruct (FrameCall.regular _ _ _ _ P C) as (vs&v&A&F&->). injection A as <-.
 destruct (equal_case _ _ _ _ _ _ D) as [[_ H]|(w&X&N&H)].
 - exact (FrameStep.stopping _ _ H).
 - exfalso;apply (M _ _ P eq_refl F). exists w;split;[exact (cell_read _ _ _ _ X)|exact N].
Qed.
Lemma raised s t :marked (image s)->run classify s None t->has done (W 1) t /\ image t=image s.
Proof.
 intros [a [P A]] E. destruct (nonzero_case _ _ _ _ _ _ E) as [[B H]|(w&U&D&H)].
 - pose proof (FrameStore.known _ _ _ _ _ P (cell_read _ _ _ _ B)) as K. rewrite A in K;discriminate K.
 - exact (Classify.raised _ _ H).
Qed.
Lemma halt s r t :proper s->closed (image s)->run FrameCode.step s r t->onward r=true->has go (W 0) t.
Proof.
 intros P A E O. pose proof (NoContinue.forwarded FrameCode.step _ _ _ eq_refl E O) as ->.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) E) as (u&G&->).
 set (s0:=set_var done (V (W 0)) s) in *.
 destruct (FrameStep.pair _ _ _ _ G) as (v&Y&H).
 destruct (raised s0 v (proj1 A) Y) as [T F].
 apply FrameFields.save;[discriminate|].
 apply (short v u (outcome_ok _ _ _ _ (P:proper s0) Y));[rewrite F;exact A|].
 exact (one_test _ _ _ _ _ _ T H).
Qed.
Lemma once s fuel :proper s->closed (image s)->tally fuel FrameCode.guard FrameCode.step single s<=1.
Proof.
 intros P H. destruct fuel;[exact (N.le_0_l _)|]. cbn [tally].
 destruct (eval s FrameCode.guard) as [[[w]| | ]|] eqn:W0;try apply N.le_0_l.
 destruct (negb _) eqn:T;[|apply N.le_0_l]. destruct (clock s=?0) eqn:G;[apply N.le_0_l|].
 destruct (evaluate (FrameCode.step,dec_clock s)) as [z u] eqn:E.
 unfold single at 1. destruct (onward z) eqn:O;[|lia].
 assert (H0:good z) by (destruct z as [[]|];try discriminate O;split;discriminate).
 rewrite FrameVisits.disabled by exact (halt (dec_clock s) z u P H (conj E H0) O);lia.
Qed.
Theorem limit Q n :1<=n->FrameContract.laws (with_guard Q)->
 CallSites.checked RootVisits.dispatch (guard Q n) RootVisits.caller->times Allowances.frames n.
Proof.
 intros A M B. rewrite FrameCode.certified.
 apply (CallTrace.attained (RootVisits.price n) RootVisits.dispatch (guard Q n));[|apply RootVisits.label].
 apply (CallProof.run _ _ _ _ (RootVisits.complete n) (CallSites.run _ _ _ RootVisits.unique B)).
 intros s L [I|D];[exact (RootVisits.loaded _ _ M _ L I)|].
 unfold RootVisits.method;rewrite actual_code. intros v E Z.
 set (u:=set_var go v s). split;[|intros t _;exact Logic.I].
 intros U;split.
 - intros k K. change (Allowances.cap (RootVisits.price n) FrameCode.loop=Some k) in K.
   rewrite RootVisits.label in K;injection K as <-. intros fuel.
   exact (N.le_trans _ _ _ (once u fuel (Seen.ok _ _ U) D) A).
 - intros h _ _ _. exact (Lexical.quiet _ _ (RootVisits.inside n) _).
Qed.
