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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit Stream Syntax Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population InnerTrace Workspace AuxWrite.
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
Import Degree CellVars CellCall Quartet WordData.
Implicit Types (lead linv:v 64).
Import Leading.
Implicit Types (gate:N) (quot:word 64).
Import EuclidCode.
Import EuclidCode Degree Leading.
Import LongDivision.
Import EuclidCode LongDivision.

Lemma walk buf i s r t : safe buf->i<=13->pointers buf s->has jx (W i) s->proper s->
 run aux_loop s r t->remain buf s r t.
Proof.
 intros A. remember (13-i) as len eqn:J. revert i s J.
 induction len as [len IH] using (well_founded_induction N.lt_wf_0).
 intros i s J B P I C E.
 pose proof (WordData.lower s _ _ i 13 (var _ _ _ I) (lit_ok s 13) ltac:(lia) ltac:(lia)) as K.
 destruct (i<?13) eqn:L.
 - apply N.ltb_lt in L.
   destruct (LoopCases.enter _ _ _ _ _ K E) as (z&u&F&Y).
   destruct (AuxWrite.update buf i (dec_clock s) _ _ A L P I C F) as [[-> [X R]] U].
   pose proof (outcome_ok _ (dec_clock s) _ _ C F) as V0.
   destruct (IH (13-(i+1)) ltac:(lia) (i+1) u eq_refl ltac:(lia) X U V0 Y) as [-> [D H]].
   split;[reflexivity|split;[exact D|exact (Buffer.join _ _ _ _ _ R H)]].
 - destruct (LoopCases.leave _ _ _ _ _ K E) as [-> ->].
   split;[reflexivity|split;[exact P|apply Buffer.same]].
Qed.
Lemma copy buf s r t : safe buf->pointers buf s->proper s->run temp s r t->remain buf s r t.
Proof.
 intros A X C E. pose proof (proj1 (proj1 (proj2 (proj2 (proj2 A))))) as K.
 destruct (Unpack.direct (Some None) _ _ _ _ _ C E) as (u&z&(vs&F&G)&Y).
 destruct X as [P [H [Q0 [S [T R]]]]].
 cbn [OPT_MMAP] in F. rewrite (var _ _ _ R),(var _ _ _ S),(lit_ok s 416) in F.
 injection F as J;subst vs.
 assert (V0:PaintLoop.set_up (work buf) 416) by (split;[exact K|lia]).
 destruct (PaintEffect.copy (work buf) (sa buf) 416 _ _ _ V0 G) as [-> [_ [_ L]]].
 destruct Y as [(v&_&[-> ->])|(U&_)];[|contradiction].
 split;[reflexivity|split;[unfold pointers;auto 7|exact L]].
Qed.
Definition entry buf s := exists i,i<=13 /\ pointers buf s /\ has jx (W i) s /\ proper s.
Lemma tally_one buf s : safe buf->entry buf s->
 forall fuel,tally fuel aux_test aux Population.single s<=13.
Proof.
 intros H (i&A&B&D&C) fuel. enough (tally fuel aux_test aux Population.single s<=13-i) by lia.
 revert i s A B D C. induction fuel as [|fuel IH];intros i s A B D C;[apply N.le_0_l|].
 cbn [tally].
 pose proof (WordData.lower s _ _ i 13 (var _ _ _ D) (lit_ok s 13) ltac:(lia) ltac:(lia)) as K.
 unfold Contract.test in K. unfold aux_test;rewrite K. destruct (i<?13) eqn:L;[|apply N.le_0_l].
 apply N.ltb_lt in L. cbn [ValWord]. change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true.
 cbn beta iota. destruct (clock s=?0);[apply N.le_0_l|].
 destruct (evaluate (aux,dec_clock s)) as [z u] eqn:E.
 unfold Population.single at 1. destruct (onward z) eqn:Y;[|lia].
 assert (R:good z) by (destruct z as [[]|];try discriminate;split;discriminate).
 destruct (AuxWrite.update buf i (dec_clock s) _ _ H L B D C (conj E R)) as [[_ [P _]] X].
 specialize (IH (i+1) u ltac:(lia) P X (proper_end _ _ _ _ E C)).
 change (1+tally fuel aux_test aux Population.single u <= 13-i). lia.
Qed.
