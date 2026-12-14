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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Quiet Walks Rate MoreCode MergeScan PrimeStep PrimeRank.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Fixpoint tail p := match p with
 | Dec _ _ _ q => tail q
 | Seq (Assign _ _ _) q => tail q
 | _ => p end.
Lemma priced p (b:N) : Meter.finite (tail p) b ->Meter.finite p b.
Proof.
 induction p;try exact (fun H=>H).
 - intros H;apply Quiet.dec,IHp;exact H.
 - destruct p1;try exact (fun H=>H).
   intros H. change b with (0+b). apply Quiet.seq;[apply promote,Charge.leaf;exact I|apply IHp2,H].
Qed.
Definition finish := Seq (While PrimeRank.negative grow)
 (Seq (While PrimeRank.positive shrink) (Call None (strlit "p256_fp_reduce") [ref rName])).
Definition proof : {b:N | Meter.finite finish b}.
Proof.
 eexists. unfold finish. eapply Quiet.seq;[eapply Walks.repeated;[exact less_zero|Rate.derive merged_ok]|].
 eapply Quiet.seq;[eapply Walks.repeated;[exact more_zero|Rate.derive merged_ok]|Rate.derive merged_ok].
Defined.
Definition fee := Eval vm_compute in proj1_sig proof.
Lemma cost : Meter.finite finish fee.
Proof. assert (B:proj1_sig proof=fee) by (vm_cast_no_check (eq_refl fee)). rewrite <-B;exact (proj2_sig proof). Qed.
Theorem mul : child blank (strlit "p256_fp_mul") fee.
Proof. eapply Meter.assign;[exact code_p256_fp_mul|]. apply priced;exact cost. Qed.
Theorem square : child blank (strlit "p256_fp_sqr") fee.
Proof. eapply Meter.assign;[exact code_p256_fp_sqr|]. apply priced;exact cost. Qed.
Eval vm_compute in fee.
