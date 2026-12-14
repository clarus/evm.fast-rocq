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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Reverse Protected JournalStore Meter MeterCall Quiet Scoped Walks Rate MoreCode EncodeScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition next s := reflect (observed (dec_clock s) (address pred)).
Lemma rank_journal e p : Protected.flow count p -> Protected.flow journal p ->
 touch p (address current) -> rank e (pop p) (fun s=>1+room (next s) 32) (slots 32).
Proof.
 intros A B M;split;[intros;apply room_cap;lia|].
 intros s C G;split;[lia|]. intros r t E R.
 destruct (moves _ A B M (dec_clock s) _ _ C E R) as (w&U&L&Y).
 unfold next,observed. unfold gives,V in U,Y.
 change (eval (dec_clock t) _) with (eval (set_clock (clock t-1) t) (address pred)).
 rewrite eval_set_clock,U,Y.
 change (1+room (reflect (w2n (word_sub w (W 32)))) 32 < 1+room (reflect (w2n w)) 32).
 rewrite smaller by (exact L || (unfold lo;lia)).
 apply N.add_lt_mono_l,room_drop;[unfold reflect;unfold mapped in L|];lia.
Qed.
Definition proof : {b:N | Meter.finite (routine guestFn_state_restore) b}.
Proof.
 eexists. cbn [routine guestFn_state_restore body].
 Rate.separate encoded_ok. eapply Walks.repeated;[eapply rank_journal|Rate.derive encoded_ok].
 - eapply Protected.proof;[exact (proj2 intact)|vm_compute;reflexivity].
 - eapply Protected.proof;[exact (proj1 intact)|vm_compute;reflexivity].
 - apply JournalStore.read.
Defined.
Definition fee := Eval vm_compute in proj1_sig proof.
Theorem cost : child blank (strlit "state_restore") fee.
Proof.
 eapply Meter.assign;[exact code_state_restore|].
 assert (B:proj1_sig proof=fee) by (vm_cast_no_check (eq_refl fee)).
 rewrite <- B;exact (proj2_sig proof).
Qed.
Eval vm_compute in fee.
