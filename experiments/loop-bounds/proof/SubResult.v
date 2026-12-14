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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubWrite SubStep SubLoop.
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
Import FrameFields Quartet Buffer ByteView WordData.
Implicit Types (i j k len high level low count:N) (big:bool).
Import Degree CellVars.
Import Degree CellVars WordData.
Import CellCall WordData.
Implicit Types (off db:N) (coef:v 64).
Import SubCode.
Import SubWrite.
Import SubStep.
Import SubLoop.

Definition result a b coef off db s r t :=
 r=Some (panSem.Return (V (W 0))) /\ last a b coef off db (memory s) (memory t).
Lemma body a b coef off db s r t : full a->full b->Buffer.separate a b->off+db<13->
 proper s->params a b coef off db s->run program s r t->result a b coef off db s r t.
Proof.
 intros A B H K C P E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) E) as (u&F&->).
 set (s0:=set_var ix (V (W 0)) s) in *.
 assert (X:position_at a b coef off db 0 s0).
 { apply (SubCode.next _ _ _ _ _ _ _ _ P);[|apply WordData.local].
   apply CellVars.under;[left;reflexivity|apply CellVars.same;reflexivity]. }
 destruct (LoopCases.seq _ _ _ _ _ (fun z t0 D=>proj1 (walk _ _ _ _ _ 0 s0 _ _ A B H K C X ltac:(lia) D)) F) as (h&G&D).
 destruct (walk _ _ _ _ _ 0 s0 _ _ A B H K C X ltac:(lia) G) as [_ R].
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok h 0) D) as [-> ->]. split;[reflexivity|exact R].
Qed.
Definition args a b coef off db := [V a;V b;coef;V (W off);V (W db)].
Theorem spec a b coef off db s r t : full a->full b->Buffer.separate a b->off+db<13->
 proper s->from s SubCode.name (args a b coef off db) r t->result a b coef off db s r t.
Proof.
 intros A B H K C (p&l&ret0&L&E&T). unfold lookup_code,SubCode.name in L;rewrite code_fq_poly_submul in L.
 cbn [Witness.binding guestFn_fq_poly_submul] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 apply (body a b coef off db u r t A B H K C);[unfold params;repeat split;reflexivity|exact E] end.
Qed.
Lemma call a b coef off db xs s r t : full a->full b->Buffer.separate a b->off+db<13->
 proper s->OPT_MMAP (eval s) xs=Some (args a b coef off db)->
 run (FrameCode.issue SubCode.name xs) s r t->
 r=None /\ locals t=locals s /\ last a b coef off db (memory s) (memory t).
Proof.
 intros A B H K C P E.
 destruct (Unpack.direct (Some None) _ _ _ _ _ C E) as (u&z&V0&Y).
 destruct (spec _ _ _ _ _ _ _ _ A B H K C (Unpack.arguments _ _ _ _ _ _ V0 P)) as [-> L].
 destruct Y as [(v&_&[-> ->])|(D&_)];[|contradiction].
 split;[reflexivity|split;[reflexivity|exact L]].
Qed.
