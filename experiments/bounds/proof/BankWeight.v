(** Quantitative adaptation of Galette crep_to_loopProof. See bank.py and crep.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte bitstring.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
Import wordLang(word_loc(..)).
From Galette.cakeml.pancake Require Import pan_common crepLang loopLang crep_to_loop.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps.
From Galette.cakeml.pancake.semantics Require Import pan_commonProps loopSem loopProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof.
Open Scope N_scope.

From Galette.cakeml.pancake.proofs Require Import crep_to_loopProof.


From Candidate Require Import CrepWeight.
From Galette.HOL.src.string Require Import string.
Open Scope hol_string_scope.
Definition ledger : list (mlstring * N) := [
 (strlit "alloc",4);
 (strlit "frame_mem_alloc",4);
 (strlit "scratch_alloc",4);
 (strlit "memcpy",14);
 (strlit "memzero",14);
 (strlit "memeq",26);
 (strlit "is_zero_bytes",3);
 (strlit "ld_be64",2);
 (strlit "st_be64",2);
 (strlit "input_blob",2);
 (strlit "output_write",3);
 (strlit "min",2);
 (strlit "max",2);
 (strlit "udivmod",7);
 (strlit "ceil_log2",3);
 (strlit "u256_ws_init",2);
 (strlit "u256_fits_word",2);
 (strlit "u256_is_zero",2);
 (strlit "u256_limb",8);
 (strlit "u256_bit",2);
 (strlit "u256_eq",2);
 (strlit "u256_lt",8);
 (strlit "u256_slt",8);
 (strlit "u256_mul",2);
 (strlit "nlz32",10);
 (strlit "div64by32",3);
 (strlit "digits_len",3);
 (strlit "divmnu",4);
 (strlit "u256_divmod",2);
 (strlit "u256_abs",2);
 (strlit "u256_sdiv",2);
 (strlit "u256_smod",2);
 (strlit "u256_addmod",2);
 (strlit "u256_mulmod",4);
 (strlit "bit_length64",12);
 (strlit "u256_bit_length",6);
 (strlit "u256_shl",10);
 (strlit "u256_shr",10);
 (strlit "u256_sar",3);
 (strlit "u256_signextend",2);
 (strlit "u256_byte",2);
 (strlit "u256_from_be",8);
 (strlit "u256_to_be32",2);
 (strlit "sha256_finish",3);
 (strlit "keccak_f1600",3);
 (strlit "keccak_absorb_block",5);
 (strlit "rlp_read_length",8);
 (strlit "rlp_item",12);
 (strlit "rlp_item_header",12);
 (strlit "_rlp_validate_items_body",3);
 (strlit "rlp_list_count",3);
 (strlit "rlp_item_total_unchecked",8);
 (strlit "rlp_bytes_to_word",10);
 (strlit "rlp_check_uint_bytes",10);
 (strlit "rlp_be_len",3);
 (strlit "rlp_put_be",3);
 (strlit "rlp_write_header",2);
 (strlit "rlp_header_len",2);
 (strlit "rlp_encode_bytes",4);
 (strlit "rlp_encode_word",4);
 (strlit "rlp_bytes_encoded_len",5);
 (strlit "rlp_word_encoded_len",2);
 (strlit "htab_first_diff",3);
 (strlit "htab_find_leaf",3);
 (strlit "htab_new_node",4);
 (strlit "htab_truncate",3);
 (strlit "htab_item",2);
 (strlit "fp_mul",2);
 (strlit "fp_sqr",2);
 (strlit "fp_pow",3);
 (strlit "mod_half",2);
 (strlit "fn_pow",3);
 (strlit "secp256k1_decompress_r",2);
 (strlit "secp256k1_ecrecover",4);
 (strlit "ssz_init",2);
 (strlit "htr_bytes_vector",2);
 (strlit "precheck_host_ssz_header",4);
 (strlit "ssz_check_offsets",7);
 (strlit "ssz_split_var_list",11);
 (strlit "decode_payload",2);
 (strlit "decode_requests",5);
 (strlit "decode_stateless_input",8);
 (strlit "validate_headers",2);
 (strlit "calculate_excess_blob_gas",2);
 (strlit "header_init",2);
 (strlit "validate_header",2);
 (strlit "key_to_nibbles",6);
 (strlit "compact_to_nibbles",2);
 (strlit "nibble_list_to_compact",5);
 (strlit "nodedb_build",3);
 (strlit "_decode_witness_node_body",3);
 (strlit "trie_walk",3);
 (strlit "mpt_nibble_key",2);
 (strlit "_insert_into_leaf",2);
 (strlit "_mpt_insert_node",3);
 (strlit "_collapse_branch",11);
 (strlit "_delete_ext_finish",6);
 (strlit "_mpt_delete_node_body",6);
 (strlit "_node_rlp_begin",2);
 (strlit "_node_rlp_finish",6);
 (strlit "_node_needs_rlp",6);
 (strlit "node_rlp",4);
 (strlit "rlp_value_encoded_len",2);
 (strlit "node_ref_len",8);
 (strlit "node_hash_cached",4);
 (strlit "node_write_ref",8);
 (strlit "node_hash",2);
 (strlit "mpt_root",2);
 (strlit "decode_transaction_rlp",2);
 (strlit "tx_has_access_list",2);
 (strlit "tx_put_to",2);
 (strlit "access_list_payload_len",3);
 (strlit "auth_list_payload_len",3);
 (strlit "tx_chain_id",2);
 (strlit "count_tokens_in_data",3);
 (strlit "state_restore",3);
 (strlit "acct_is_empty",2);
 (strlit "htab_union_into",3);
 (strlit "track_ancestor_access",4);
 (strlit "lst_push",2);
 (strlit "lst_upsert_idx",3);
 (strlit "bal_list_remove_idx",3);
 (strlit "update_builder_from_tx",6);
 (strlit "bal_sort_gt",7);
 (strlit "sort_elems",2);
 (strlit "build_block_access_list_rlp",6);
 (strlit "validate_block_access_list_gas_limit",3);
 (strlit "sat_word",2);
 (strlit "add_sat",2);
 (strlit "ceil32",2);
 (strlit "is_valid_delegation",9);
 (strlit "check_gas",2);
 (strlit "charge_gas",2);
 (strlit "charge_state_gas",2);
 (strlit "stack_pop",2);
 (strlit "stack_push",5);
 (strlit "stack_push_bool",1);
 (strlit "extend_memory",5);
 (strlit "buffer_read",3);
 (strlit "is_valid_jumpdest",4);
 (strlit "require_not_static",2);
 (strlit "warm_after_charge",2);
 (strlit "op_push",1);
 (strlit "code_imm",2);
 (strlit "decode_single",4);
 (strlit "recover_authority",5);
 (strlit "prepare_dispatch",2);
 (strlit "op_dispatch",61);
 (strlit "frame_prologue",4);
 (strlit "frame_epilogue",2);
 (strlit "finish_child",4);
 (strlit "run_frames",3);
 (strlit "start_child",4);
 (strlit "depth0_prepare",2);
 (strlit "process_message",2);
 (strlit "create_finish",6);
 (strlit "set_retdata",4);
 (strlit "generic_create",2);
 (strlit "ripemd160_init",2);
 (strlit "rmd_f",8);
 (strlit "rmd_k",8);
 (strlit "rmd_kp",8);
 (strlit "ripemd160_block",6);
 (strlit "ripemd160",3);
 (strlit "blake2_init",2);
 (strlit "bn_from_be",6);
 (strlit "bn_to_be",3);
 (strlit "bn_mul",6);
 (strlit "bn_divmnu",4);
 (strlit "be_top_bit",3);
 (strlit "p256_fp_mul",6);
 (strlit "p256_fp_sqr",6);
 (strlit "bn254_init",2);
 (strlit "fq12_reduce",3);
 (strlit "fe_mul",4);
 (strlit "fe_sqr",2);
 (strlit "fe_add",3);
 (strlit "fe_sub",3);
 (strlit "fe_neg",3);
 (strlit "fe_mul_small",3);
 (strlit "fq12_frob",3);
 (strlit "fq_poly_deg",3);
 (strlit "fq_poly_submul",3);
 (strlit "bls_consts_init",2);
 (strlit "bls_fp_is_zero",2);
 (strlit "bls_fp_eq",2);
 (strlit "bls_fp_lt_raw",12);
 (strlit "bls_fp_half_can",2);
 (strlit "bls_fp_pow",3);
 (strlit "fp2_is_zero",2);
 (strlit "g2_neg",2);
 (strlit "iso_horner_fp",3);
 (strlit "kzg_decompress_g1",2);
 (strlit "kzg_load_g1",2);
 (strlit "bls_precompiles_init",2);
 (strlit "bls_g1_msm_discount",2);
 (strlit "bls_g2_msm_discount",2);
 (strlit "pre_bls_g1_add",2);
 (strlit "pre_bls_g1_msm",2);
 (strlit "pre_bls_g2_add",2);
 (strlit "pre_bls_g2_msm",2);
 (strlit "pre_bls_pairing",2);
 (strlit "pre_bls_map_fp_to_g1",2);
 (strlit "pre_bls_map_fp2_to_g2",2);
 (strlit "pre_kzg_point_evaluation",2);
 (strlit "pre_blake2f",2);
 (strlit "run_precompile",36);
 (strlit "logs_encoded_bound",3);
 (strlit "encode_logs",3);
 (strlit "extract_deposit_data",2);
 (strlit "tx_is_blob",2);
 (strlit "tx_is_setcode",2);
 (strlit "is_valid_versioned_hashes",5)
].
Definition bank name := match ALOOKUP ledger name with Some k => k | _ => 0 end.
Lemma main_zero : bank (strlit "main") = 0.
Proof. vm_cast_no_check (eq_refl 0). Qed.
Global Opaque bank.
Section Measures.
Context {a : N} {ffi_t : Type}.
Implicit Types (s t u : crepSem.state a ffi_t) (p q : crepLang.prog a).
(** k is the cost of the continuation. Early exits discard it. *)
Fixpoint need p (k : N) : N :=
 match p with
 | crepLang.Dec _ e x => comparisons e + need x k
 | crepLang.Assign _ e | crepLang.StoreGlob _ e | crepLang.ShMem _ _ e => comparisons e + k
 | crepLang.Store x y | crepLang.StoreByte x y | crepLang.Store32 x y =>
    comparisons x + comparisons y + k
 | crepLang.Seq x y => need x (need y k)
 | crepLang.If e x y => comparisons e + N.max (need x (k+1)) (need y (k+1))
 | crepLang.While e x => comparisons e + 2 + k
 | crepLang.Return es => countList es
 | crepLang.Raise _ | crepLang.Break _ | crepLang.Continue _ => 0
 | crepLang.Call h name es => countList es + (bank name + (
     match h with Some (_,Some (_,x)) => N.max k (need x (k+2))
                | Some _ => k | _ => 0 end) - (match h with None => 36 | _ => 35 end))
 | _ => k
 end.
Fixpoint ceiling p : N :=
 match p with
 | crepLang.Seq x y | crepLang.If _ x y => N.max (ceiling x) (ceiling y)
 | crepLang.Dec _ _ x | crepLang.Call (Some (_,Some (_,x))) _ _ => ceiling x
 | crepLang.While e x => N.max (ceiling x) (comparisons e + need x 0)
 | _ => 0
 end.
Definition covered m name p := need p 0 <= bank name /\ ceiling p <= m.
Definition prices m s := forall name args p,
 FLOOKUP (crepSem.code s) name = Some (args,p) -> covered m name p.
Definition resume (r : option (crepSem.result a)) k := match r with None => k | _ => 0 end.
Definition credit p s r t cost := forall m k, ceiling p <= m -> prices m s ->
 cost + resume r k + (N.max 35 m+1)*crepSem.clock t <= need p k + (N.max 35 m+1)*crepSem.clock s.
Lemma unchanged p s r t cost : crepSem.clock t <= crepSem.clock s ->
 (forall k, cost+resume r k <= need p k) -> credit p s r t cost.
Proof. intros H G m k _ _. apply N.add_le_mono;[apply G|apply N.mul_le_mono_l,H]. Qed.
Lemma carry m p s r t : crepSem.evaluate (p,s) = (r,t) -> prices m s -> prices m t.
Proof. intros E G. unfold prices. rewrite (crepProps.evaluate_code_invariant _ _ _ _ E). exact G. Qed.
End Measures.
