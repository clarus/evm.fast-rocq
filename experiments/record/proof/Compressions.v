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
From Candidate.Round Require Import Mapped Charge Progress Affine BlockCode BufferBlocks Estimate Sweep Scan Knowledge Static.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import KeccakInit LogicShell InputCopy.
Definition kName := strlit "keccak_absorb_block".
Definition sName := strlit "sha256_block".
Definition rName := strlit "ripemd160_block".
Lemma kstep : callee kName 42.
Proof. exact (as_callee _ _ _ code_keccak_absorb_block (from_cost _ _ KeccakInit.absorb)). Qed.
Lemma sstep : callee sName 0.
Proof. apply (basic_ok _ _);vm_compute;reflexivity. Qed.
Lemma rstep : callee rName 416.
Proof.
 eapply as_callee;[exact code_ripemd160_block|].
 derive basic_ok.
Qed.
Definition blocks := freshPrice basic rName 416.
Lemma blocks_ok : menu blocks.
Proof. exact (insert _ _ _ basic_ok rstep). Qed.
Ltac display :=
 match goal with |- ?x <= ?y => let k := eval vm_compute in x in idtac "cost" k;vm_compute;first [reflexivity|discriminate] end.
Definition kPrice := 49916596553.
Definition sPrice := 40825257442.
Definition rPrice := 243007485369.
Theorem k_cost : callee (strlit "keccak256") kPrice.
Proof.
 eapply as_callee;[exact code_keccak256|]. cbn [routine guestFn_keccak256 body].
 eapply relax. apply Mapped.bind. eapply Mapped.chain;[derive blocks_ok|].
 apply Mapped.bind. eapply Mapped.chain;
 [eapply chunks;[exact k256|exact kstep|discriminate|unfold hi;lia]|derive blocks_ok]. reflexivity.
Qed.
Theorem s_cost : callee (strlit "sha256") sPrice.
Proof.
 eapply as_callee;[exact code_sha256|]. cbn [routine guestFn_sha256 body].
 eapply relax. eapply Mapped.chain;[derive blocks_ok|].
 apply Mapped.bind. eapply Mapped.chain;
 [eapply chunks;[exact s256|exact sstep|discriminate|unfold hi;lia]|derive blocks_ok]. reflexivity.
Qed.
Theorem r_cost : callee (strlit "ripemd160") rPrice.
Proof.
 eapply as_callee;[exact code_ripemd160|]. cbn [routine guestFn_ripemd160 body].
 eapply relax. do 5 (eapply Mapped.chain;[apply leaf;exact I|]).
 apply Mapped.bind. eapply Mapped.chain;
 [eapply chunks;[exact r160|exact rstep|discriminate|unfold hi;lia]|derive blocks_ok]. reflexivity.
Qed.
