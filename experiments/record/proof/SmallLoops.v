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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Buffers Estimate Foundation Nibbles BlockCode BlockRead Scan Static Compressions.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import LogicShell InputCopy NarrowTable.
Lemma set_reads k x e a : needs e a -> touch (Assign k x e) a.
Proof.
 intros A s H r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|] eqn:K;[exact (A _ H _ K)|injection E as U V;subst;contradiction].
Qed.
Definition lengthTicks := 1+slots 1.
Theorem length_price : callee (strlit "rlp_read_length") lengthTicks.
Proof.
 eapply as_callee;[exact code_rlp_read_length|]. cbn [routine guestFn_rlp_read_length body].
 eapply relax. eapply Mapped.chain;[derive basic_ok|]. do 2 apply Mapped.bind.
 eapply Mapped.chain;[|apply leaf;exact I].
 eapply (Nibbles.progress _ _ _ _ 1 0);[unfold hi;lia|
   apply Access.prefix,set_reads,op_second,byte_read|reflexivity|reflexivity|derive basic_ok].
 reflexivity.
Qed.
Definition bloomTicks := kPrice+9.
Theorem bloom : callee (strlit "add_to_bloom") bloomTicks.
Proof.
 eapply as_callee;[exact code_add_to_bloom|]. cbn [routine guestFn_add_to_bloom body].
 eapply relax.
 eapply Charge.after;[exact priced_heap_mark|]. eapply Charge.after;[exact priced_alloc|].
 eapply Mapped.chain;[eapply direct;[exact k_cost|exact I]|].
 eapply from_cost,initialize. eapply InputCopy.after.
 - apply (line _ 6 2 _ 0);[reflexivity|reflexivity|vm_compute;reflexivity|].
   apply (charge_sound installed _ none_ok);reflexivity.
 - apply (charge_sound installed _ NarrowTable.refined_ok _ 1);vm_compute;reflexivity.
 - reflexivity.
Qed.
