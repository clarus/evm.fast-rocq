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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence.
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


Lemma code_frame_open : FLOOKUP installed (strlit "frame_open")=binding guestFn_frame_open.
Proof. exact (eq_refl (binding guestFn_frame_open) <: FLOOKUP installed (strlit "frame_open")=binding guestFn_frame_open). Qed.
Definition name :=strlit "frame_open".
Definition child :=strlit "child".
Definition record :=strlit "rec".
Definition kind :=strlit "kind".
Definition parent :=strlit "parent".
Definition msg :=strlit "msg".
Definition done :=Seq (Assign Global ev (ref child)) (Seq (Assign Global cc (ref record))
 (panLang.Return (ref child))).
Definition fields :=
 Seq (SpineWrite.put record 0 (ref parent))
 (Seq (SpineWrite.put record 8 (Var Global cc))
 (Seq (SpineWrite.put record 16 (ref kind))
 (Seq (SpineWrite.put record 40 (ref msg)) done))).
Definition zero :=issue (strlit "memzero") [ref record;lit 104].
Definition fill :=Seq zero fields.
Definition allocate :=DecCall record One ArenaNew.scratch [lit 104] fill.
Definition build :=Dec parent One (Var Global ev) (DecCall child One FrameNew.name [ref msg] allocate).
Lemma actual :routine guestFn_frame_open=build.
Proof. reflexivity. Qed.
Definition globals_ok m :=ScalarGlobal.held cc m /\ ScalarGlobal.held FrameRefill.empty m.
Lemma transfer s id vs r t :globals_ok (image s)->from s id vs r t->globals_ok (image t).
Proof.
 intros [A B] E;split;exact (ScalarGlobal.returned _ _ _ _ _ _ A E) || exact (ScalarGlobal.returned _ _ _ _ _ _ B E).
Qed.
Lemma store s a i e x p v t :proper s->has record a s->gives s e x->
 run (Seq (SpineWrite.put record i e) p) s (Some (panSem.Return v)) t->
 exists u,proper u /\ locals u=locals s /\ image u=write (image s) a i x /\ Mapped.mapped (plus a i) /\
 run p u (Some (panSem.Return v)) t.
Proof.
 intros C A X E.
 destruct (NoReturn.last (SpineWrite.put record i e) _ _ _ _ eq_refl E) as (u&B&G).
 destruct (SpineWrite.store _ _ _ _ _ _ _ _ C A X B) as [_ [T [L [_ M]]]].
 assert (D:globals u=globals s).
 { destruct B as [B H]. unfold SpineWrite.put in B;rewrite evaluate_unfold in B;cbn [evaluate_body] in B.
   assert (Y:gives s (SpineWrite.field record i) (plus a i)) by (apply WordData.add;[exact A|reflexivity]).
   unfold gives,V in Y,X;rewrite Y,X in B. cbn [ValWord flatten mem_stores] in B;unfold mem_store in B.
   destruct (classical_dec _);[|reject B]. injection B as <-. reflexivity. }
 exists u;split;[exact (outcome_ok _ _ _ _ C B)|].
 split;[exact L|split;[unfold image;rewrite M,D;reflexivity|auto]].
Qed.
Lemma finish s a b v t :has child a s->has record b s->
 run done s (Some (panSem.Return v)) t->
 v=V a /\ current (image t) (FrameChain.frame a b) /\ memory t=memory s.
Proof.
 intros A B E.
 destruct (NoReturn.last (Assign Global ev (ref child)) _ _ _ _ eq_refl E) as (h1&E1&B1).
 destruct (Scratch.place _ _ _ _ _ _ (var _ _ _ A) E1) as [_ ->].
 set (s0:=set_global ev (V a) s) in *.
 destruct (NoReturn.last (Assign Global cc (ref record)) _ _ _ _ eq_refl B1) as (h2&E2&B2).
 destruct (Scratch.place s0 _ _ _ _ _ (var s0 _ _ B) E2) as [_ ->].
 set (s1:=set_global cc (V b) s0) in *.
 destruct (LoopCases.ret _ _ _ _ _ (var s1 child _ A) B2) as [H ->]. injection H as ->. repeat split;reflexivity.
Qed.
