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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep.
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

Lemma ignore k ks p : motion unitUp top p=Some false->protects k p->moves k false ks p.
Proof.
 intros M A s l t L I V E. pose proof (A _ _ L E) as H.
 exists l. split;[exact (stack_saved _ _ _ _ _ M I E H)|split;[|discriminate]].
 unfold balance. rewrite (Spine.room k _ _ (proj1 H));lia.
Qed.
Lemma compose k strict ks ks' p q : motion unitUp top p=Some false->
 (forall s t,run p s None t->carries ks s->carries ks' t) ->
 protects k p->moves k strict ks' q ->moves k strict ks (Seq p q).
Proof.
 intros M F A B s stk t L I V E. destruct (pair _ _ _ _ L E) as (Y&u&H&K&J).
 pose proof (A _ _ Y H) as R.
 exact (set_post _ _ _ _ _ _ (proj1 R) (B _ _ _ K (stack_saved _ _ _ _ _ M I H R) (F _ _ H V) J)).
Qed.
Definition fixed ks p := forallb (fun key=>match motion unitUp key p with
 | Some false=>true|_=>false end) ks.
Lemma keeps k strict ks p q : motion unitUp top p=Some false ->fixed ks p=true->
 protects k p ->moves k strict ks q ->moves k strict ks (Seq p q).
Proof.
 intros M H A B. eapply compose;[exact M| |exact A|exact B].
 intros s t E V key Y. unfold fixed in H. rewrite forallb_forall in H. specialize (H _ Y).
 destruct (motion unitUp key p) as [[]|] eqn:U;try discriminate H.
 destruct (V _ Y) as [w W]. exists w. exact (Carried.shrinks _ _ U _ _ _ W (proj1 E)).
Qed.
Lemma calls k strict ks key sh f args p :
 top<>key->(~In key ks)->
 (forall s vs v t,proper s->from s f vs (Some (panSem.Return v)) t->preserved k s t)->
 moves k strict ks p->moves k strict ks (DecCall key sh f args p).
Proof.
 intros D X F M s stk t L I V E. destruct (resumed _ _ _ _ _ _ _ L E) as (v&u&h&(vs&_&B)&Y&U&H&->).
 pose proof (F _ _ _ _ (Seen.ok _ _ L) B) as R.
 set (g:=Meter.later s key v u).
 refine (close_post k strict _ _ _ _ _ D (set_post _ _ s g _ _ (proj1 R) (M g stk _ U _ _ H))).
 - split;[apply CellVars.later;[assumption|apply I]|exact (Spine.holds k s g _ R (proj2 I))].
 - intros x J. destruct (V _ J) as (z&Z). exists z. apply CellVars.later;[congruence|assumption].
Qed.
Definition follow := Assign Local top (SpineWrite.cell top 0).
Lemma pop k s a stk t : stack k s (a::stk)->run follow s None t->stack k t stk /\ same s t.
Proof.
 intros [X [M [Y [N K]]]] E.
 destruct (Unpack.setting _ _ _ _ _ E) as (v&F&_&->).
 destruct (Access.load _ _ _ F) as (b&A&_&U).
 assert (B:gives s (SpineWrite.field top 0) a).
 { rewrite <- (Cyclic.zero a). apply WordData.add;[exact X|reflexivity]. }
 unfold gives,V in B. rewrite B in A. injection A as <-. rewrite Y in U;subst v.
 split;[split;[apply WordData.local|]|reflexivity].
 exact (Spine.holds k s (set_var top (Val (Word (front stk))) s) stk (Spine.skip _ _) K).
Qed.
Definition pops k p := forall s a l t,live p s ->stack k s (a::l) ->run p s None t ->
 stack k t l /\ same s t.
Lemma prefix k p : motion unitUp top p=Some false->protects k p->pops k (Seq p follow).
Proof.
 intros M B s a l t L I E. destruct (pair _ _ _ _ L E) as (Y&u&H&K&J).
 pose proof (B _ _ Y H) as R. destruct (pop _ _ _ _ _ (stack_saved _ _ _ _ _ M I H R) J) as [W T].
 split;[exact W|]. unfold same in *. rewrite T. exact (proj1 R).
Qed.
Lemma local k sh key e p : top<>key ->pops k p ->pops k (Dec key sh e p).
Proof.
 intros D M s a l t L [X I] E. destruct (TableTrace.dec_run _ _ _ _ _ _ _ L E) as (v&u&A&Y&B&K&->).
 set (g:=set_var key v s).
 assert (Z:stack k g (a::l)).
 { split;[exact (FrameFields.other _ _ _ _ _ D X)|exact (Spine.holds k s g _ (Spine.skip _ _) I)]. }
 destruct (M _ _ _ _ B Z K) as [[W T] U].
 split;[split;[apply FrameFields.save;assumption|]|exact U].
 exact (Spine.holds k u (restore key s u) l (Spine.skip _ _) T).
Qed.
