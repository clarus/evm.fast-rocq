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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode BorrowWrite CreateCatch RootPrefix StartPath StartResult.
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




Lemma attempt s t :proper s->run maybe s None t->
 (exists v u,from s prologue [] (Some (panSem.Return v)) u /\ t=Meter.later s done v u) \/
 (exists v u h,fails s prologue [] v u /\
   FrameCall.returns (Meter.later s err v u) handler [v] h /\
   t=set_locals (locals (Meter.later s err v u)) h).
Proof.
 intros P [E H]. unfold maybe in E;rewrite evaluate_unfold in E;cbn [evaluate_body OPT_MMAP] in E.
 rewrite (proj1 P) in E. destruct (lookup_code _ _ _) as [[p [loc ret0]]|] eqn:L;[|discriminate E].
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s loc) in E. destruct (evaluate (p,Meter.entry s loc)) as [z u] eqn:G.
 destruct z as [[| | | |v|id v| ]|];try discriminate E.
 - destruct (negb _);[discriminate E|]. destruct (is_valid_value _ _ _ _);[|discriminate E].
   injection E as E. left. exists v,u;split;[|symmetry;exact E].
   exists p,loc,ret0;split;[exact L|split;[split;[exact G|apply finished]|exact Logic.I]].
 - destruct (bool_decide _) eqn:I;[|discriminate E]. apply bool_decide_spec in I;subst id.
   destruct (FLOOKUP _ _);[|discriminate E]. destruct (_ && _)%bool;[|discriminate E].
   fold (Meter.later s err v u) in E.
   destruct (FrameCall.regular (Meter.later s err v u) handler [ref err] t (proper_end _ _ _ _ G P)
      (conj E normal)) as (w&h&A&B&T).
   assert (Y:OPT_MMAP (eval (Meter.later s err v u)) [ref err]=Some [v]).
   { cbn [OPT_MMAP eval ref Meter.later set_var set_locals locals].
     rewrite FLOOKUP_UPDATE. destruct (decide _);[reflexivity|congruence]. }
   rewrite Y in A. injection A as <-. right;exists v,u,h. split;[|auto].
   exists p,loc,ret0;split;[exact L|split;[split;[exact G|split;discriminate]|exact Logic.I]].
Qed.
Lemma after Q n s f v t :StartResult.rules Q n->proper s->RootPrefix.saved (image s) f->
 has done (W 0) s->run (Seq maybe ready) s (Some (panSem.Return v)) t->
 RootDone.guard Q n (image t).
Proof.
 intros [M [A B]] P H D E. destruct (NoReturn.last maybe _ _ _ _ eq_refl E) as (u&G&U).
 destruct (attempt _ _ P G) as [(w&h&F&->)|(w&h&b&F&T&->)].
 - refine (StartResult.after Q n (Meter.later s done w h) t w v (A _ _ _ _ P H F) _ U).
   cbn [eval ref Meter.later set_var set_locals locals];rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
 - destruct (B _ _ _ _ P H F) as [C R]. pose proof (proj1 C) as [Y Z].
   destruct (proj2 (proj2 (proj2 C))) as [x X].
   pose proof (FrameException.checked (Meter.later s err w h) _ _ _ _ _
     (from_end s _ _ _ _ P F) Y Z X T) as V0.
   refine (StartResult.caught Q n (set_locals (locals (Meter.later s err w h)) b) _ _ _ _ U).
   + split;[exact (StartResult.marked _ _ _ C V0)|exact (R _ V0)].
   + exact (CellVars.later s h err done w _ ltac:(discriminate) D).
Qed.
Theorem started Q n :StartResult.rules Q n->StartPath.started (RootDone.guard Q n).
Proof.
 intros M s f t P H (v&p&l&ret0&L&G&_). unfold lookup_code,launch in L;rewrite code_frame_start in L.
 cbn [Witness.binding guestFn_frame_start] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p.
 match type of G with run _ ?u _ _ =>
   change (run StartCode.start u (Some (panSem.Return v)) t) in G end.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok _ 0) G) as (u&B&->).
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok _ 0) B) as (h&A&->).
 match type of A with run _ ?q _ _ =>
   exact (after Q n q f v h M P H (WordData.local _ _ _) A) end.
Qed.
Theorem bound Q n :1<=n->FrameContract.laws (with_guard Q)->StartResult.rules Q n->
 times Allowances.frames n.
Proof. intros A M R. exact (RootDone.limit _ _ A M (StartPath.run _ (started _ _ R) (proj1 R))). Qed.
