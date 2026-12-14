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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow.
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

Definition init k key ks p := forall s a t,live p s ->has key a s->cursor s a->mapped a->
 carries ks s->run p s None t -> has top a t /\ preserved k s t.
Definition install key := Assign Local top (ref key).
Lemma done k key ks : init k key ks (install key).
Proof.
 intros s a t L A C M K E. destruct (LoopCases.set _ _ _ _ _ _ (WordData.var _ _ _ A) E) as [_ ->].
 split;[apply WordData.local|exact (Spine.skip k s)].
Qed.
Lemma after k key ks p : motion unitUp top p=Some false -> protects k p->init k key ks (Seq (install key) p).
Proof.
 intros Q P s a t L A C M K E. destruct (SpineStep.pair _ _ _ _ L E) as (_&u&B&Y&H).
 destruct (LoopCases.set _ _ _ _ _ _ (WordData.var _ _ _ A) B) as [_ ->].
 split;[exact (Carried.shrinks _ _ Q _ _ _ (WordData.local _ _ _) (proj1 H))|exact (P _ _ Y H)].
Qed.
Lemma prefix k key ks p q : motion unitUp key p=Some false-> fixed ks p=true->
 protects k p->init k key ks q->init k key ks (Seq p q).
Proof.
 intros Q X P R s a t L A C M K E. destruct (SpineStep.pair _ _ _ _ L E) as (Y&u&B&Z&H).
 pose proof (P _ _ Y B) as J.
 assert (U:cursor u a) by (unfold cursor;rewrite (proj1 J);exact C).
 assert (V:carries ks u).
 { intros y I. destruct (K y I) as (w&W). exists w. unfold fixed in X. rewrite forallb_forall in X.
   specialize (X y I). destruct (motion unitUp y p) as [[]|] eqn:G;try discriminate X.
   exact (Carried.shrinks _ _ G _ _ _ W (proj1 B)). }
 destruct (R _ _ _ Z (Carried.shrinks _ _ Q _ _ _ A (proj1 B)) U M V H) as [D F].
 split;[exact D|exact (Spine.trans _ _ _ _ J F)].
Qed.
Lemma write k key ks i e p : pitch k->0<i<k->TableWrites.small ks e=true->
 init k key ks p->init k key ks (Seq (put key i e) p).
Proof.
 intros P I B R s a t L A C M K E. destruct (SpineStep.pair _ _ _ _ L E) as (Y&u&X&Z&H).
 assert (N:TableGuard.one ks s).
 { intros y J v F. destruct (K y J) as [w W]. unfold has in W;rewrite W in F;injection F as <-. reflexivity. }
 destruct (store_any _ _ _ _ _ _ (Seen.ok _ _ Y) A (fun v=>TableWrites.single _ _ _ v B N) X)
   as [w J].
 pose proof (kept _ _ _ _ _ _ P I C M J) as T.
 assert (U:cursor u a) by (unfold cursor;rewrite (proj1 T);exact C).
 assert (V:carries ks u).
 { intros y G. destruct (K y G) as (z&W). exists z. exact (CellVars.read_set _ _ _ _ W (proj1 J)). }
 destruct (R _ _ _ Z (CellVars.read_set _ _ _ _ A (proj1 J)) U M V H) as [D F].
 split;[exact D|exact (Spine.trans _ _ _ _ T F)].
Qed.
Definition frame key k p := DecCall key One SpineAlloc.alloc [lit k] (Seq (put key 0 (ref top)) p).
Lemma added k strict ks key p : pitch k -> top<>key -> (~In key ks) ->
 init k key ks p->moves k strict ks (frame key k p).
Proof.
 intros P D X R s stk t L [T U] K E.
 destruct (resumed _ _ _ _ _ _ _ L E) as (v&u&h&(vs&F&A)&Y&Z&H&->).
 injection F as <-.
 destruct (reserve _ _ _ _ (Seen.ok _ _ L) A) as (a&->&J).
 set (g:=Meter.later s key (V a) u) in *.
 destruct (SpineStep.pair _ _ _ _ Z H) as (L1&b&M&L2&N).
 assert (C:has key a g) by apply WordData.local.
 assert (Q:has top (front stk) g) by exact (CellVars.later _ _ _ _ _ _ D T).
 destruct (link k key s a g (ref top) b stk P U J (Seen.ok _ _ Z) C Q M) as (I&B&Y1&G&W).
 assert (S:carries ks b).
 { intros y O. destruct (K y O) as (z&V0). exists z. eapply CellVars.read_set;[|exact Y1].
   apply CellVars.later;[congruence|exact V0]. }
 destruct (R _ _ _ L2 (CellVars.read_set _ _ _ _ C Y1) G W S N) as (C1&C2).
 refine (close_post k strict _ _ _ _ _ D _).
 exists (a::stk). split;[split;[exact C1|exact (Spine.holds _ _ _ _ C2 I)]|].
 unfold price,balance. rewrite (Spine.room k _ _ (proj1 C2)),counted. split;[lia|intros;lia].
Qed.
