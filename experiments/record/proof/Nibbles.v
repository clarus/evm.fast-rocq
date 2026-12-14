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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Buffers BlockCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Definition nibbleTicks := slots 4 + slots 1.
Lemma progress e p a i d b : 0<d<=hi ->
 touch p (Op Add [Var Local a;Var Local i]) ->
 motion unitUp a p=Some false -> motion (Plus (n2w d)) i p=Some true ->
 bound p b -> bound (While e p) (slots d*(1+b)).
Proof.
 intros D A C E H. apply (affine _ _ _ d b D A).
 - exact (sum_shifts _ _ _ _ _ (fixed_var _ _ C) (shift_var _ _ _ E)).
 - exact H.
Qed.
Ltac read_bytes d :=
 eapply (progress _ _ _ _ d 0); [unfold hi;lia|
    first [apply declare_read,byte_read|apply Access.prefix,byte_write|
           apply Access.prefix,test_read,cmp_left,byte_read]|
    reflexivity|reflexivity|apply from_cost;apply (charge_sound installed _ none_ok);reflexivity].
Theorem key_cost : callee (strlit "key_to_nibbles") nibbleTicks.
Proof.
 eapply as_callee;[exact code_key_to_nibbles|].
 cbn [routine guestFn_key_to_nibbles body]. apply Mapped.bind.
 eapply relax;[eapply Mapped.chain;[read_bytes 4|eapply Mapped.chain;[read_bytes 1|apply leaf;exact I]]|reflexivity].
Qed.
Theorem compact_cost : callee (strlit "nibble_list_to_compact") (slots 1).
Proof.
 eapply as_callee;[exact code_nibble_list_to_compact|].
 cbn [routine guestFn_nibble_list_to_compact body]. do 2 apply Mapped.bind.
 eapply relax;[|]. eapply Mapped.chain.
 - apply from_cost;apply (charge_sound installed _ none_ok _ 0);reflexivity.
 - apply Mapped.bind. eapply Mapped.chain;[read_bytes 1|apply leaf;exact I].
 - reflexivity.
Qed.
From Candidate.Round Require Import Foundation.
Theorem prefix_cost : callee (strlit "common_prefix_length") (1+slots 1).
Proof.
 eapply as_callee;[exact code_common_prefix_length|].
 cbn [routine guestFn_common_prefix_length body]. apply (after _ 0 _ _ _ _ (slots 1));[apply (old_price _ _ 26%nat);vm_compute;reflexivity|]. apply Mapped.bind.
 eapply relax;[eapply Mapped.chain;[read_bytes 1|apply leaf;exact I]|reflexivity].
Qed.
