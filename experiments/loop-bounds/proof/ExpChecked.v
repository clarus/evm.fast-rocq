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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpDebit Length256.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
Import FrameCode FrameFields FrameCall FrameContract.
Implicit Types (b k n:N).
Import Grade.
Implicit Types (l:Level).
Import GradeRules GradeInvoke.
From Candidate Require Import FeeTable.
Import GradeTable.
Implicit Types (D:grades).
Import GradeTable.

Definition common := derive (list_of OpIndex.basic) FeeTable.ordering.
Definition exp := strlit "op_exp".
Definition pop := strlit "stack_pop".
Definition shape4 := Comb [One;One;One;One].
Definition tail :=
 DecCall (strlit "r") shape4 (strlit "u256_exp") [ref (strlit "base");ref (strlit "exponent")]
   (Seq (issue (strlit "stack_push") [ref (strlit "r")])
    (Seq (issue (strlit "pc_add") [lit 1]) (panLang.Return (lit 0)))).
Lemma code : FLOOKUP installed exp=Witness.binding guestFn_op_exp.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_op_exp)). Qed.
Lemma ingredients :
 (common pop,common Length256.bytes,walk (GradeTable.lookup common) Charged tail Charged) =
 (Some Open,Some Open,Some Closed).
Proof. vm_cast_no_check (eq_refl (Some Open,Some Open,Some Closed)). Qed.
Lemma pool J : checks J->correct J OpIndex.basic ->sound J common.
Proof. intros H M. apply inferred;[exact H|apply table,M]. Qed.
Local Opaque common.
Lemma triple (a1 a2 a3:option Level) : (a1,a2,a3)=(Some Open,Some Open,Some Closed) ->
 a1=Some Open /\ a2=Some Open /\ a3=Some Closed.
Proof. intro H. injection H as -> -> ->. auto. Qed.
Lemma exp_ok J : checks J->sound J common->specification J exp Charged.
Proof.
 intros M A. destruct (triple _ _ _ ingredients) as [K [B L]].
 pose proof (A _ _ K) as P.
 apply (GradeRules.sound _ _ _ _ code).
 eapply (GradeInvoke.binding _ _ _ _ _ _ _ Open Open Open Closed);
 [intros s vs _;apply P|reflexivity|].
 eapply (GradeInvoke.binding _ _ _ _ _ _ _ Open Open Open Closed);
 [intros s vs _;apply P|reflexivity|].
 apply (length_and_debit J tail M (A _ _ B)).
 exact (GradeCheck.correct _ _ _ (GradeTable.ok _ _ M A) _ _ _ L).
Qed.
Definition extended := line common exp Charged.
Theorem checked J : checks J->correct J OpIndex.basic ->sound J extended.
Proof.
 intros H M. assert (C:sound J common).
 { exact (pool _ H M). }
 exact (line_ok _ _ _ _ C (exp_ok _ H C)).
Qed.
