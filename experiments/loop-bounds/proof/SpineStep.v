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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite.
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

Definition carries ks s := forall key,In key ks ->exists w,has key w s.
Definition balance k s stk := Spine.left k s+depth stk.
Definition price k s stk := Spine.left k s+balance k s stk.
Definition post k strict s stk t := exists l,stack k t l /\
 balance k t l<=balance k s stk /\
 (strict=true -> price k t l<price k s stk).
Definition moves k strict ks p := forall s stk t,live p s->stack k s stk->carries ks s->
 run p s None t ->post k strict s stk t.
Definition protects k p := forall s t,live p s->run p s None t->preserved k s t.
Definition apart k p := forall s t,live p s->run p s None t->
 forall a,occupied k s a->memory t a=memory s a.
Lemma protects_ok k p : Protected.flow arena p ->apart k p ->protects k p.
Proof.
 intros M A s t L H. split;[exact (M _ _ _ (Seen.ok _ _ L) (proj1 H) Logic.I)|exact (A _ _ L H)].
Qed.
Lemma no_store k p : Stationary.silent p=true ->protects k p.
Proof.
 intros M s t L E. pose proof (Stationary.test _ M _ _ _ E) as H.
 split.
 - exact (f_equal (fun v=>FLOOKUP (globals v) arena) H).
 - intros a _. rewrite (Stationary.memory_eq _ _ H);reflexivity.
Qed.
Lemma pair p q s t : live (Seq p q) s->run (Seq p q) s None t->
 live p s /\ exists u,run p s None u /\ live q u /\ run q u None t.
Proof.
 intros L H. split;[exact (Successor.next _ _ _ _ L (Seen.lhs _ _ _))|].
 destruct (TableTrace.after _ _ _ _ _ L H) as [[W _]|U];[contradiction|exact U].
Qed.
Lemma join k p q : protects k p ->protects k q->protects k (Seq p q).
Proof.
 intros A B s t L E. destruct (pair _ _ _ _ L E) as (Y&u&H&K&M).
 exact (Spine.trans _ _ _ _ (A _ _ Y H) (B _ _ K M)).
Qed.
Lemma choose k e p q : protects k p->protects k q->protects k (If e p q).
Proof.
 intros A B s t L E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&W&H).
 pose proof (Successor.next _ _ _ _ L (Seen.choice _ _ _ _ _ W)) as X.
 destruct (negb _);[exact (A _ _ X H)|exact (B _ _ X H)].
Qed.
Lemma stack_saved k p s stk t : motion unitUp top p=Some false->stack k s stk->
 run p s None t->preserved k s t->stack k t stk.
Proof.
 intros M I E H. exact (keeps _ _ _ _ H (Carried.shrinks _ _ M _ _ _ (proj1 I) (proj1 E)) I).
Qed.
Lemma set_post k strict s t u stk : same s t->post k strict t stk u->post k strict s stk u.
Proof.
 intros M (l&H&A&B). exists l. unfold price,balance in *. rewrite (Spine.room k _ _ M) in A,B;auto.
Qed.
Lemma close_post k strict key s t u stk :
 top<>key -> post k strict s stk u ->post k strict s stk (restore key t u).
Proof.
 intros M (l&[Y H]&A&B). exists l. split;[split;[exact (FrameFields.save _ _ _ _ _ M Y)|]|split;assumption].
 exact (Spine.holds _ _ (restore key t u) _ (Spine.skip k u) H).
Qed.
Lemma begin k strict ks e p key :
 key<>top->(~In key ks)->moves k strict (key::ks) p ->moves k strict ks (Dec key One e p).
Proof.
 intros D X M s stk t L I V E. destruct (TableTrace.dec_run _ _ _ _ _ _ _ L E) as ([[w]| | ]&u&A&Y&B&K&->);try discriminate Y.
 refine (close_post k strict _ _ _ _ _ (not_eq_sym D) _).
 set (g:=set_var key (WordData.V w) s).
 refine (set_post _ _ s g _ _ eq_refl (M g stk _ B _ _ K)).
 - split;[apply FrameFields.other;[congruence|apply I]|exact (Spine.holds k s g _ (Spine.skip _ _) (proj2 I))].
 - intros x [J|J];[subst x;exists w;apply WordData.local|].
   destruct (V _ J) as (z&H). exists z. apply FrameFields.other;[congruence|assumption].
Qed.
Lemma branch k strict ks e p q : moves k strict ks p->moves k strict ks q->moves k strict ks (If e p q).
Proof.
 intros A B s stk t L I V E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&W&H).
 pose proof (Successor.next _ _ _ _ L (Seen.choice _ _ _ _ _ W)) as X.
 destruct (negb _);[exact (A _ _ _ X I V H)|exact (B _ _ _ X I V H)].
Qed.
