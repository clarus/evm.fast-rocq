From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.pancake Require Import panLang.
From InitE.Guest Require Import Ast.
From Candidate Require Import Source Guest CertificateTable Fees.
Open Scope hol_string_scope.
Open Scope N_scope.
From Galette.HOL.src.finite_maps Require Import alist.
From Candidate Require Import Tour Counters FeeTable.
Definition menu : list (funname * N) := [
 (strlit "memcpy",1);
 (strlit "memzero",1);
 (strlit "memeq",1);
 (strlit "is_zero_bytes",1);
 (strlit "input_blob",1);
 (strlit "output_write",1);
 (strlit "udivmod",1);
 (strlit "ceil_log2",1);
 (strlit "div64by32",1);
 (strlit "digits_len",1);
 (strlit "divmnu",2);
 (strlit "digits_divmod",1);
 (strlit "u256_exp",19);
 (strlit "u256_from_be",1);
 (strlit "u256_to_be_min",2);
 (strlit "sha256_finish",2);
 (strlit "sha256",2);
 (strlit "keccak_f1600",1);
 (strlit "keccak_absorb_block",1);
 (strlit "keccak256",3);
 (strlit "rlp_read_length",1);
 (strlit "rlp_list_count",22);
 (strlit "_rlp_validate_items_body",19);
 (strlit "rlp_list_to_slices",6);
 (strlit "rlp_bytes_to_word",1);
 (strlit "rlp_be_len",1);
 (strlit "rlp_put_be",1);
 (strlit "htab_first_diff",1);
 (strlit "htab_find_leaf",1);
 (strlit "htab_set",1);
 (strlit "htab_truncate",4);
 (strlit "htab_keys",2);
 (strlit "fp_pow",13);
 (strlit "modinv_bin",7);
 (strlit "fn_pow",111);
 (strlit "ec_mul",290);
 (strlit "ec_mul2",292);
 (strlit "merkleize",2);
 (strlit "merkleize_progressive",14);
 (strlit "htr_pcontainer",1);
 (strlit "ssz_check_offsets",3);
 (strlit "ssz_split_var_list",2);
 (strlit "decode_requests",1);
 (strlit "decode_bytes_list",2);
 (strlit "decode_stateless_input",1);
 (strlit "htr_payload",53);
 (strlit "htr_request_list",374);
 (strlit "hdr_word_field",1);
 (strlit "validate_headers",541);
 (strlit "taylor_exponential",45);
 (strlit "key_to_nibbles",1);
 (strlit "nibble_list_to_compact",1);
 (strlit "common_prefix_length",1);
 (strlit "nodedb_build",59);
 (strlit "_decode_witness_node_body",87);
 (strlit "trie_walk",4);
 (strlit "_mpt_insert_node",25);
 (strlit "_collapse_branch",1);
 (strlit "_mpt_delete_node_body",31);
 (strlit "_node_rlp_finish",18);
 (strlit "_node_rlp_fill",41);
 (strlit "build_mpt_indexed",26);
 (strlit "decode_account_from_leaf",1);
 (strlit "encode_account",1);
 (strlit "tx_scalar_word",1);
 (strlit "decode_access_list",67);
 (strlit "decode_blob_hashes",20);
 (strlit "decode_authorizations",151);
 (strlit "access_list_payload_len",7);
 (strlit "tx_put_access_list",17);
 (strlit "tx_put_blob_hashes",6);
 (strlit "auth_list_payload_len",30);
 (strlit "tx_put_authorizations",96);
 (strlit "count_tokens_in_data",1);
 (strlit "calculate_intrinsic_cost",1);
 (strlit "state_restore",52);
 (strlit "destroy_storage",56);
 (strlit "htab_union_into",53);
 (strlit "merge_tx_into_block",70);
 (strlit "lst_upsert_idx",1);
 (strlit "add_nonce_change",1);
 (strlit "bal_list_remove_idx",2);
 (strlit "update_builder_from_tx",654);
 (strlit "bal_sort_gt",1);
 (strlit "sort_elems",3);
 (strlit "bal_encode_account",50);
 (strlit "build_block_access_list_rlp",159);
 (strlit "validate_block_access_list_gas_limit",5);
 (strlit "compute_jumpdests",1);
 (strlit "op_log",23);
 (strlit "evm_init",1);
 (strlit "set_delegation",2613);
 (strlit "ripemd160_block",5);
 (strlit "ripemd160",2);
 (strlit "fq_mul_small",9);
 (strlit "fq12_reduce",13);
 (strlit "fq12_mul",8);
 (strlit "fq12_sqr",12);
 (strlit "fe_mul_small",3);
 (strlit "fe_sub",5);
 (strlit "ecp_mul",1420);
 (strlit "fe_add",5);
 (strlit "fq12_twist",7);
 (strlit "fe_neg",4);
 (strlit "fq12_frob",36);
 (strlit "bn254_miller_raw",4027);
 (strlit "fq_poly_deg",2);
 (strlit "fq_poly_submul",8);
 (strlit "fq12_inv",11);
 (strlit "fq12_pow_words",17);
 (strlit "bn254_pairing_check",2343);
 (strlit "bn_from_be",1);
 (strlit "bn_divmnu",2);
 (strlit "be_top_bit",2);
 (strlit "bn_mul",1);
 (strlit "bn_to_be",1);
 (strlit "modexp",15);
 (strlit "blake2b_f",9);
 (strlit "pre_blake2f",4);
 (strlit "bls_fp_pow",149);
 (strlit "g1_mul",2798);
 (strlit "g2_mul",8084);
 (strlit "bls_fp_inv_raw",6);
 (strlit "pair_miller_loop",26130);
 (strlit "fp12_pow_absx",13495);
 (strlit "bls_g1_msm_exec",2367);
 (strlit "bls_g2_msm_exec",6605);
 (strlit "bls_pairing_exec",9239);
 (strlit "iso_horner_fp",152);
 (strlit "iso_map_g1",75);
 (strlit "fp2_pow",397);
 (strlit "swu_sqrt_division_fp2",645);
 (strlit "swu_g2",645);
 (strlit "iso_horner_fp2",484);
 (strlit "p256_fp_sqr",3);
 (strlit "p256_fp_mul",3);
 (strlit "p256_ec_mul2",503);
 (strlit "incorporate_child_on_success",7);
 (strlit "run_frames",1367253);
 (strlit "add_to_bloom",1);
 (strlit "logs_bloom",14);
 (strlit "logs_encoded_bound",1);
 (strlit "encode_logs",29);
 (strlit "encode_execution_requests",5);
 (strlit "compute_requests_hash",12);
 (strlit "compute_state_root",293);
 (strlit "fork_init",1);
 (strlit "block_rlp_length",11);
 (strlit "payload_header",28);
 (strlit "is_valid_versioned_hashes",379);
 (strlit "check_transaction",1);
 (strlit "process_transaction",457);
 (strlit "process_withdrawals",449);
 (strlit "process_general_purpose_requests",46);
 (strlit "execute_block",233505);
 (strlit "run_attempt",1)].
Definition price f := match ALOOKUP menu f with Some k => k | _ => 0 end.
Lemma certified : forallb (admitted_body rates price) guestAst = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem complete_menu : complete rates price installed.
Proof.
 apply (install_max _ _ _ certified). intros f x p r H. rewrite FLOOKUP_EMPTY in H. discriminate.
Qed.
Lemma ceiling : forallb (fun x => snd x <=? 1367253) menu = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem most f : price f <= 1367253.
Proof.
 unfold price. destruct (ALOOKUP menu f) as [v|] eqn:E;[|lia].
 apply ALOOKUP_In in E. apply N.leb_le. exact (proj1 (forallb_forall _ _) ceiling _ E).
Qed.
