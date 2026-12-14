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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Iteration HeapRoom HeapFlow HeapList HeapConsume EqualBytes Static TxLists TxPrice CheckCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma limit e p b : spends p -> bound p b ->
 bound (While e p) ((1+629145)*(1+b)).
Proof.
 intros A B. eapply (repeat_cost _ _ (fun s=>1+HeapConsume.credit s));[|exact B].
 split;[intros;apply N.add_le_mono_l,N.le_min_l|].
 intros s C G;split;[lia|]. intros r t E R.
 apply N.add_lt_mono_l. eapply N.le_lt_trans;[apply N.le_min_r|]. exact (A (dec_clock s) _ _ C E ltac:(destruct r as [[]|];try contradiction;exact I)).
Qed.
Definition run : {b:N | callee (strlit "is_valid_versioned_hashes") b}.
Proof.
 eexists. eapply as_callee;[exact code_is_valid_versioned_hashes|]. cbn [routine guestFn_is_valid_versioned_hashes body].
 do 7 apply Mapped.bind.
 eapply Mapped.chain;[|Static.derive transactions_ok].
 eapply limit;[apply HeapConsume.called;HeapList.derive base_ok|].
 do 2 TxLists.price_call transactions_ok.
 eapply Mapped.chain;[|apply leaf;exact I].
 eapply Mapped.fork;[|apply leaf;exact I]. do 2 apply Mapped.bind.
 eapply Progress.ordinary_loop;[reflexivity|].
 eapply Mapped.chain;[Static.derive transactions_ok|].
 eapply EqualBytes.read32;Static.derive transactions_ok.
Defined.
Definition fee := Eval vm_compute in proj1_sig run.
Theorem cost : callee (strlit "is_valid_versioned_hashes") fee.
Proof.
 assert (B:proj1_sig run=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig run).
Qed.
Eval vm_compute in fee.
