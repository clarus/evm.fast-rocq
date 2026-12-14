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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).

Definition result_of J s k t :=
 (has done (W 1) t /\ image t=image s) \/ (has done (W 0) t /\ strict J s k t).
Lemma raised s t : run signal s None t -> has done (W 1) t /\ image t=image s.
Proof.
 intros A. destruct (LoopCases.set _ _ _ _ _ _ (lit_ok s 1) A) as [_ ->].
 split;[apply WordData.local|reflexivity].
Qed.
Ltac unequal := vm_compute;discriminate.
Lemma bypc J s k t : laws J -> proper s -> J (image s) k->FrameFields.ready (image s) ->
 has done (W 0) s ->run by_pc s None t -> result_of J s k t.
Proof.
 intros M P I R H A. destruct (Unpack.scope _ _ _ _ _ _ _ A) as (v&u&V&_&E&->).
 destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&F&Y).
 destruct (negb _).
 - destruct (raised _ _ Y) as [B L]. left;split;[apply save;[unequal|exact B]|exact L].
 - destruct (handled J op _ (set_var pc v s) k _ _ u (dispatch_ok _ M)
      (exception_ok _ M) P I R Y) as [N K].
   right. split;[|exact N]. apply save;[unequal|].
   apply K;[unequal|]. apply other;[unequal|exact H].
Qed.
Theorem reduce J s k t : laws J ->proper s->J (image s) k->
 has done (W 0) s ->run classify s None t ->result_of J s k t.
Proof.
 intros M P I H A. destruct (nonzero_case _ _ _ _ _ _ A) as [[B E]|(w&V&D&E)].
 - destruct (equal_case _ _ _ _ _ _ E) as [[W Y]|(w&V&D&Y)].
   + left;exact (raised _ _ Y).
   + apply bypc;[exact M|exact P|exact I| |exact H|exact Y].
     split;[exact (cell_read _ _ _ _ B)|exists w;split;[exact (cell_read _ _ _ _ V)|exact D]].
 - left;exact (raised _ _ E).
Qed.
