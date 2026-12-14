From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import MotionProof BufferCost DynCost InferPrice PhaseTable ParseCost.
From Candidate Require Import LogicShell KeccakInit.
From Candidate Require Import MainCost PrefixCost ParseBreak.
From Candidate Require Import BeforeMain GenericCall.
From Candidate Require Import OffsetCheck InputGuard.
From Candidate Require Import OffsetCall FixedPass FixedTable.
From Galette.cakeml.semantics Require Import ast.
Import panLang.
From Candidate Require Import FlowCheck ReadLength.
From Candidate Require Import SplitList.
From Candidate Require Import Propagate.
From Candidate Require Import CountReturn.
From Candidate Require Import LengthBound.
From Candidate Require Import DecodeList MainBranches Reduced RollOption.
From Candidate Require Import FirstFail ListTotal.
Definition refined := sweep_table (put (put fixedTable
 (strlit "ssz_split_var_list") firstList) (strlit "decode_bytes_list") fewerTicks).
Definition directNames := [
 strlit "mem_init";strlit "sha256_init";strlit "keccak_init";strlit "ssz_init";
 strlit "mpt_init";strlit "u256_ws_init";strlit "secp256k1_init";strlit "bn254_init";
 strlit "bls_precompiles_init";strlit "ripemd160_init";strlit "blake2_init";strlit "header_init";
 strlit "evm_init";strlit "fork_init";strlit "alloc";strlit "decode_host_input"].
Definition directPrices := Eval vm_compute in (List.map refined directNames).
Lemma known : List.map refined directNames=directPrices.
Proof. vm_cast_no_check (eq_refl directPrices). Qed.
Set Printing Width 100000.
Eval vm_compute in directPrices.
Definition detail := Eval vm_compute in (List.map refined planNames).
Lemma costs_checked : List.map refined planNames=detail.
Proof. vm_cast_no_check (eq_refl detail). Qed.
Eval vm_compute in detail.
Definition parseAmount := Eval vm_compute in (narrow refined (routine guestFn_decode_host_input)).
Eval vm_compute in parseAmount.
Lemma parse_cost : narrow refined (routine guestFn_decode_host_input)=parseAmount.
Proof. vm_cast_no_check (eq_refl parseAmount). Qed.
Theorem refined_ok {F} : @Sound F installed refined.
Proof.
 apply sweep_ok. refine (put_sound _ _ _ _ _ bytes_code tighter).
 exact (put_sound _ _ _ _ fixed_sound list_code list_price).
Qed.
