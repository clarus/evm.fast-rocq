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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode BorrowWrite CreateCatch.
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

Lemma snapshot_ok s vs v t :from s make_snapshot vs (Some (panSem.Return v)) t->image t=image s.
Proof.
 intros (p&l&ret0&L&G&_). unfold lookup_code,make_snapshot in L;rewrite code_state_snapshot in L.
 cbn [Witness.binding guestFn_state_snapshot] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p l ret0.
 destruct (Unpack.leave _ _ _ _ G) as (w&_&_&->);reflexivity.
Qed.
Lemma no_recovery :Terminal.exits recovery=true.
Proof. reflexivity. Qed.
Lemma init_return s t :proper s->run trial s None t->exists u,
 FrameCall.returns s init [] u /\ image t=image u.
Proof.
 intros C E.
 destruct (CreateCatch.either _ _ _ _ _ None _ C Logic.I E) as (vs&u&G&T).
 injection G as <-.
 destruct T as [[A [_ ->]]|(v&F&B)].
 - exists u;split;[exact A|reflexivity].
 - exfalso;exact (Terminal.no _ no_recovery (Meter.later s perr v u) _ (from_end s _ _ _ _ C F) B).
Qed.
Definition opened m f :=exists s (w:panSem.v 64) t,
 live RootVisits.caller s /\ eval s (ref OpenCode.msg)=Some w /\
 from s OpenCode.name [w;V (W 0)] (Some (panSem.Return (V (exec f)))) t /\ m=image t /\
 FrameChain.chain m f [].
Inductive prepared f :World->Prop :=
 | no_init m :opened m f->prepared f m
 | did_init s t :proper s->opened (image s) f->FrameCall.returns s init [] t->prepared f (image t).
Lemma initialize_ok s t f :proper s->opened (image s) f->run initialize s None t->
 prepared f (image t).
Proof.
 intros C A E.
 destruct (BorrowWrite.after _ _ _ _ _ _ _ C E) as (v&u&h&(vs&F&D)&_&H&->).
 set (s0:=Meter.later s before v u) in *.
 destruct (Unpack.scope _ _ _ _ _ _ _ H) as (w&h1&_&_&G&->).
 set (s1:=set_var reserve w s0) in *.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s1 0) G) as (h2&U&->).
 set (s2:=set_var perr (V (W 0)) s1) in *.
 assert (P:proper s2) by exact (from_end _ _ _ _ _ C D).
 destruct (init_return _ _ P U) as (b&J&L).
 change (prepared f (image h2)). rewrite L. refine (did_init _ _ _ P _ J).
 change (opened (image u) f). rewrite (snapshot_ok _ _ _ _ D);exact A.
Qed.
Lemma taken s t f :proper s->opened (image s) f->run prep s None t->prepared f (image t).
Proof.
 intros C M E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&U);destruct (negb _).
 - exact (initialize_ok _ _ _ C M U).
 - destruct (LoopCases.skip _ _ _ U) as [_ ->];apply no_init,M.
Qed.
Definition saved m f :=exists m0 w,prepared f m0 /\ m=write m0 (cont f) 24 w.
Definition preserved :=forall s t f,proper s->opened (image s) f->FrameCall.returns s init [] t->
 FrameChain.chain (image t) f [].
Lemma same f m :preserved->prepared f m->FrameChain.chain m f [].
Proof.
 intros M A. destruct A as [m (s&w&t&_&_&_&_&C)|s t C I R];[exact C|exact (M _ _ _ C I R)].
Qed.
Lemma recorded f m :preserved->saved m f->FrameChain.chain m f [].
Proof.
 intros M (m0&w&I&->). pose proof (same _ _ M I) as C.
 refine (proj1 (FrameCongruence.preserve m0 (write m0 (cont f) 24 w) f [] _ C)).
 split;[apply FrameCongruence.write_cc;lia|].
 unfold FrameCongruence.same_links;repeat split;apply elsewhere;lia.
Qed.
