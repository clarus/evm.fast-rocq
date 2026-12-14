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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc.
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

Definition field key i := Op Add [ref key;lit i] : exp 64.
Definition put key i e := Store (field key i) e.
Definition cell key i := panLang.Load One (field key i).
Definition written s a w t := locals t=locals s /\ same s t /\ memory t=(a =+ Word w) (memory s).
Lemma store key i e s a w r t : proper s->has key a s ->gives s e w ->run (put key i e) s r t->
 r=None /\ mapped (plus a i) /\ written s (plus a i) w t.
Proof.
 intros C A B [E R]. unfold put in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 assert (Y:gives s (field key i) (plus a i)) by (apply WordData.add;[exact A|reflexivity]).
 unfold gives,V in Y,B. rewrite Y,B in E.
 cbn [ValWord flatten mem_stores] in E;unfold mem_store in E.
 destruct (classical_dec _) as [X|];[|reject E]. injection E as <- <-.
 split;[reflexivity|split;[exact (word_mapped _ _ C X)|repeat split;reflexivity]].
Qed.
Lemma store_any key i e s a t : proper s->has key a s->
 (forall v,eval s e=Some v->shape_of v=One)->run (put key i e) s None t->
 exists w,written s (plus a i) w t.
Proof.
 intros P A M E. assert (exists v,eval s e=Some v) as (v&X).
 { destruct E as [E _]. unfold put in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s (field key i)) as [[[w]| | ]|];try discriminate E.
   destruct (eval s e) as [v|];[exists v;reflexivity|discriminate E]. }
 specialize (M _ X). destruct v as [[w]| | ];try discriminate M.
 exists w;exact (proj2 (proj2 (store key _ _ _ _ _ _ _ P A X E))).
Qed.
Lemma kept k i s a w t : pitch k->0<i<k->cursor s a->mapped a->
 written s (plus a i) w t->preserved k s t.
Proof.
 intros P I H M [_ [B T]]. split;[exact B|].
 intros b [Y [g [J Z]]]. unfold cursor in H,J. rewrite H in J. injection J as <-.
 rewrite T. unfold UPDATE. destruct (decide _) as [E|];[|reflexivity].
 exfalso. assert (F:w2n (plus a i)=w2n a+i) by
  (apply Cyclic.small_add;unfold pitch in P;unfold mapped,hi in M;lia).
 apply (f_equal (@w2n 64)) in E. destruct Z as [Z|Z];[rewrite Z in E|];lia.
Qed.
Lemma push k s t a u stk : pitch k->linked k s stk->change k s a t->mapped a->
 written t a (front stk) u ->linked k u (a::stk) /\ left k u+1<=left k s.
Proof.
 intros P H C M [L [D U]]. pose proof C as (g&A&J&B&S).
 split;[split;[split;[exact M|exists a;split;[unfold cursor;rewrite D;exact B|auto]]|split]|].
 - rewrite U;unfold UPDATE;destruct (decide _);congruence.
 - split;[intros b Y;exact (proj2 (pushed _ _ _ _ _ P M C (member _ _ _ H _ Y)))|].
   eapply saved;[|exact H]. intros b Y. destruct (pushed _ _ _ _ _ P M C Y) as [T F].
   split;[exact (shift _ _ _ _ D T)|]. rewrite U,S. unfold UPDATE.
   destruct (decide _) as [X|];[subst b;unfold pitch in P;exfalso;lia|reflexivity].
 - rewrite (Spine.room _ _ _ D). apply (decrease_ptr _ _ _ g a P M);try assumption.
   rewrite J in M |- *;apply below;assumption.
Qed.
Lemma link k key s a t e u stk : pitch k->linked k s stk ->change k s a t->proper t->
 has key a t->gives t e (front stk)->run (put key 0 e) t None u->
 linked k u (a::stk) /\ left k u+1<=left k s /\ locals u=locals t /\ cursor u a /\ mapped a.
Proof.
 intros P H C R A B E. destruct (store _ _ _ _ _ _ _ _ R A B E) as [_ [M T]].
 rewrite Cyclic.zero in M,T. destruct (push _ _ _ _ _ _ P H C M T) as [I X].
 destruct C as (g&_&_&Y&_). split;[exact I|split;[exact X|split;[exact (proj1 T)|]]].
 split;[unfold cursor;rewrite (proj1 (proj2 T));exact Y|exact M].
Qed.
