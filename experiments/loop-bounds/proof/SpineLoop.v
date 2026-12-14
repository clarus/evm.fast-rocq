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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush.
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

Lemma loop_plain e p : Falls.plain (While e p).
Proof.
 intros s. remember (clock s) as k eqn:J. revert s J.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try solve [injection E as U V;subst;contradiction].
 destruct (negb _);[|injection E as <-;reflexivity].
 destruct (clock s=?0) eqn:S0;[injection E as U V;subst;contradiction|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [z u] eqn:G.
 pose proof (evaluate_clock _ _ _ _ G) as K. cbn [dec_clock set_clock clock] in K.
 apply N.eqb_neq in S0. destruct z as [[]|];try (injection E as U V;subst;try contradiction;reflexivity);
 exact (IH (clock u) ltac:(lia) u eq_refl _ _ E H).
Qed.
Ltac plain :=
 first [apply Falls.assign|apply Falls.after|apply DeletePrice.store|apply DeletePrice.notify|
        apply Falls.skip|apply loop_plain|apply Falls.choose;plain|apply Falls.seq;plain|
        apply Falls.dec;plain|apply DeletePrice.local;plain].
Lemma runs e p k : Falls.plain p ->moves k false [] p->
 forall s stk t,live (While e p) s ->stack k s stk-> run (While e p) s None t->
 exists l,stack k t l /\ balance k t l<=balance k s stk.
Proof.
 intros Q P s. remember (clock s) as n eqn:J;revert s J.
 induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 intros s J stk t L I [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:V0;try discriminate E.
 destruct (negb _) eqn:T;[|injection E as <-;exists stk;split;[exact I|reflexivity]].
 destruct (clock s=?0) eqn:Z;[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:G.
 assert (D:enabled e s) by (exists w;auto).
 assert (F:Motion.returns z) by (destruct z as [[]|];try exact Logic.I;discriminate E).
 pose proof (Q _ _ _ G F) as A;subst z.
 pose proof (Successor.next _ _ _ _ L (Seen.body _ _ _ D)) as Y.
 destruct (P (dec_clock s) stk _ Y (Spine.keeps k s (dec_clock s) stk (Spine.skip _ _) (proj1 I) I) ltac:(intros key X;contradiction) (conj G normal)) as (l&B&O&_).
 pose proof (evaluate_clock _ _ _ _ G) as K. cbn [dec_clock set_clock clock] in K. apply N.eqb_neq in Z.
 destruct (IH (clock u) ltac:(lia) u eq_refl l t
   (Successor.next _ _ _ _ L (Seen.again _ _ _ _ _ D G eq_refl)) B (conj E H)) as (j&U&W).
 exists j;split;[exact U|exact (N.le_trans _ _ _ W O)].
Qed.
Lemma no_null s t : proper s->has top (W 0) s->run follow s None t->False.
Proof.
 intros C H E. destruct (Unpack.setting _ _ _ _ _ E) as (v&V&_).
 destruct (Access.load _ _ _ V) as (a&A&Y&_).
 pose proof (WordData.add _ _ _ _ _ (WordData.var _ _ _ H) (lit_ok s 0)) as B.
 unfold gives,SpineWrite.field,WordData.V in *. rewrite B in A. injection A as <-.
 pose proof (word_mapped _ _ C Y) as K. change (lo<=0<hi) in K. unfold lo in K;lia.
Qed.
Lemma consume k strict ks p : motion unitUp top p=Some false->protects k p ->
 moves k strict ks (Seq p follow).
Proof.
 intros M A s stk t L I V E. destruct stk as [|a l].
 - destruct (SpineStep.pair _ _ _ _ L E) as (Y&u&H&K&J).
   exfalso. exact (no_null _ _ (Seen.ok _ _ K) (Carried.shrinks _ _ M _ _ _ (proj1 I) (proj1 H)) J).
 - destruct (SpineFlow.prefix _ _ M A _ _ _ _ L I E) as [X R].
   exists l. split;[exact X|]. unfold price,balance. rewrite (Spine.room k _ _ R),Spine.counted. split;[lia|intros;lia].
Qed.
