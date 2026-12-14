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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope Upstream ClassRates ClassFollow SmallReserve SmallCall SmallCode SmallBook SmallTop SmallEntry HeavyRates HeavyClaim HeapBound Euclidean EuclidSites EuclidCode SmallRows SmallBits PairBits PowerBits HornerBits SmallStride TailBounds ByteRuns HashRuns .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances Knowledge CheckCode Bindings LayerBound .
Implicit Types (r z:option (panSem.result 64)).
Implicit Types (A:Sample) (e:exp 64).
Implicit Types (xs:list instance).

Implicit Types (E:Policy) (h:Info) (a b k n:N) (x:varname) (f:funname).
Import SmallReserve.
Import SmallCall.
Implicit Types (T:Rates).
Import SmallCode.
Import SmallBook SmallTop.
Import SmallEntry.
Import SmallRows.


Definition short :list instance :=[
 (at_fn guestFn_fq_mul_small 0,64);
 (at_fn guestFn_u256_to_be_min 0,32);
 (at_fn guestFn_u256_exp 0,256);
 (at_fn guestFn_ec_mul2 0,256);
 (at_fn guestFn_p256_ec_mul2 0,256);
 (at_fn guestFn_fp2_pow 0,768);
 (at_fn guestFn_bls_fp_pow 0,384);
 (at_fn guestFn_fq12_pow_words 0,2816);
 (at_fn guestFn_iso_horner_fp 0,15);
 (at_fn guestFn_iso_horner_fp2 0,3);
 (at_fn guestFn_keccak_absorb_block 0,17);
 (at_fn guestFn_keccak_absorb_block 1,17);
 (at_fn guestFn_rlp_be_len 0,8);
 (at_fn guestFn_memcpy 1,3);
 (at_fn guestFn_memcpy 3,7);
 (at_fn guestFn_memzero 1,3);
 (at_fn guestFn_memzero 3,7);
 (at_fn guestFn_memeq 1,3);
 (at_fn guestFn_memeq 3,7)].
Theorem short_ok:Population.lives short.
Proof.
 constructor;[exact SmallBits.fq_mul_small|].
 constructor;[exact SmallBits.u256_to_be_min|].
 constructor;[exact SmallBits.u256_exp|].
 constructor;[exact PairBits.ec_mul2|].
 constructor;[exact PairBits.p256_ec_mul2|].
 constructor;[exact PowerBits.fp2_pow|].
 constructor;[exact PowerBits.bls_fp_pow|].
 constructor;[exact PowerBits.fq12_pow_words|].
 constructor;[exact HornerBits.iso_horner_fp|].
 constructor;[exact HornerBits.iso_horner_fp2|].
 constructor;[exact SmallStride.keccak_absorb_block0|].
 constructor;[exact SmallStride.keccak_absorb_block1|].
 constructor;[exact HashRuns.rlp|].
 constructor;[exact TailBounds.memcpy_3|].
 constructor;[exact TailBounds.memcpy_7|].
 constructor;[exact TailBounds.memzero_3|].
 constructor;[exact TailBounds.memzero_7|].
 constructor;[exact TailBounds.memeq_3|].
 constructor;[exact TailBounds.memeq_7|].
 constructor.
Qed.

Definition long :list instance :=[
 (at_fn guestFn_keccak256 0,slots 136);
 (at_fn guestFn_sha256 0,slots 64);
 (at_fn guestFn_ripemd160 0,slots 64);
 (at_fn guestFn_state_restore 0,slots 32)].
Theorem long_ok:Population.lives long.
Proof.
 constructor;[exact HashRuns.keccak256_0|].
 constructor;[exact HashRuns.sha256_0|].
 constructor;[exact HashRuns.ripemd160_0|].
 constructor;[exact HashRuns.undo|].
 constructor.
Qed.

Lemma append xs (ys:list instance):Population.lives xs->Population.lives ys->Population.lives (List.app xs ys).
Proof. intros M N. apply List.Forall_app;split;assumption. Qed.
Definition basic:=List.app short SmallRows.basics.
Definition extended:=List.app long basic.
Definition all:=List.app ByteRuns.sites extended.
Lemma basic_ok:times Allowances.frames HeavyClaim.fuel->Population.lives basic.
Proof. intros M. exact (append _ _ short_ok (SmallRows.earned M)). Qed.
Lemma extended_ok:times Allowances.frames HeavyClaim.fuel->Population.lives extended.
Proof. intros M. exact (append _ _ long_ok (basic_ok M)). Qed.
Lemma all_ok:times Allowances.frames HeavyClaim.fuel->Population.lives all.
Proof. intros M. exact (append _ _ ByteRuns.quotas (extended_ok M)). Qed.
