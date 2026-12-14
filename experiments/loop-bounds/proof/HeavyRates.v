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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Stream Ledger Catalogue Counts Weights Four Classes Groups TinyWeights Bands Attach Wrapped MeasuredPhase.
From Candidate Require Import GasBilling FeeTable Reduced RollOption.
From Stdlib Require Import List.
Import ListNotations.
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope ClassRates ClassFollow.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances.
Implicit Types (r z:option (panSem.result 64)).
Implicit Types (A:Sample) (e:exp 64).
Implicit Types (xs:list instance).

From Candidate.Round Require Import Affine Access.
From Candidate.Round Require Import LayerBound Stream .
From Candidate.VisitBounds Require Import DispatchCount DispatchScope CountThree CountScalar CountBits ReadRow ReadBatches .
From Galette.cakeml.compiler.encoders.asm Require Import asm.
Import panLang asm.
Implicit Types (b c n k d:N).

Definition caps n k : list instance :=
 [(DispatchCount.block,n);(Allowances.frames,k);
  (at_fn guestFn_fp12_pow_absx 0,64);
  (at_fn guestFn_g1_mul 0,256);
  (at_fn guestFn_g2_mul 0,640);
  (at_fn guestFn_pair_miller_loop 0,63);
  (at_fn guestFn_bls_g1_msm_exec 0,slots 160);
  (at_fn guestFn_bls_g2_msm_exec 0,slots 288);
  (at_fn guestFn_bls_pairing_exec 0,slots 384);
  (at_fn guestFn_ecp_mul 0,256);
  (at_fn guestFn_bn254_miller_raw 0,64);
  (at_fn guestFn_bn254_pairing_check 0,slots 192);
  (at_fn guestFn_set_delegation 0,slots 120)].

Lemma lives n k :times DispatchCount.block n->times Allowances.frames k->Population.lives (caps n k).
Proof.
 intros M A. repeat constructor;first [exact M|exact A|exact CountThree.fp12_pow_absx|
   exact CountScalar.g1_mul|exact CountScalar.g2_mul|exact CountThree.pair_miller_loop|
   exact ReadBatches.bls_g1_msm_exec|exact ReadBatches.bls_g2_msm_exec|exact ReadBatches.bls_pairing_exec|
   exact CountBits.ecp_mul|exact CountThree.bn254_miller_raw|exact ReadBatches.bn254_pairing_check|exact ReadRow.delegation].
Qed.
Definition count n k :=ClassFollow.result observe_all (caps n k) Classes.large.
Local Opaque route_for ClassFollow.result.
Theorem enough n k b: count n k=Some b->times DispatchCount.block n->times Allowances.frames k->
 StageBudget LayerBound.largeTurns b.
Proof.
 intros C M A. unfold count in C. exact (ClassFollow.sound observe_all (caps n k) Classes.large (lives n k M A) b C).
Qed.
Local Transparent ClassFollow.result.
Set Printing Width 10000.
Eval vm_compute in (count 0 0).
Eval vm_compute in (count 0 1).
Eval vm_compute in (count 1 0).
Eval vm_compute in (count 1 1).
Eval vm_compute in (count 10000 (2^28)).
Eval vm_compute in (count (slots 16) (2^46)).
