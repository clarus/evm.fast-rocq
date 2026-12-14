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
From Candidate.VisitBounds Require Import VisitCap InspectCap Follow.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).

From Candidate.Round Require Import CheckCode Bindings.
Lemma still select fs B D : quiet D -> quiet (grouped observe_all select fs B D).
Proof.
 revert B D. induction fs as [|f fs IH];intros B D M;[exact M|]. apply IH.
 unfold Groups.advance. destruct (amounts B f);[assumption|].
 destruct (FLOOKUP installed f) as [[ps [p sh]]|];[|assumption].
 destruct (fee observe_all (amounts B) p);[reflexivity|assumption].
Qed.
Lemma clear_route select : quiet (route_for select).
Proof. exact (still select FeeTable.ordering origin blank eq_refl). Qed.
Local Opaque limits route_for.
Theorem run select b : top (limits select) (routine guestFn_run_attempt)=Some b ->
 estimate (route_for select) (routine guestFn_run_attempt) b.
Proof.
 intros E. exact (see (route_for select) (limits select) (clear_route select) (from_limit _ _ (correct select)) (routine guestFn_run_attempt) b E).
Qed.
Theorem entry_bound D b : estimate D (routine guestFn_run_attempt) b ->
 estimate (schedule D) Reduced.entry b.
Proof.
 intros H.
 pose proof (InspectCap.lift _ _ _ b code_run_attempt H) as W0.
 assert (E1:estimate (stage1 D) (routine guestFn_attempt_l1) b).
 { refine (see _ _ _ W0 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (InspectCap.lift _ _ _ b code_attempt_l1 E1) as W1.
 assert (E2:estimate (stage2 D) (routine guestFn_attempt_l2) b).
 { refine (see _ _ _ W1 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (InspectCap.lift _ _ _ b code_attempt_l2 E2) as W2.
 assert (E3:estimate (stage3 D) (routine guestFn_attempt_l3) b).
 { refine (see _ _ _ W2 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (InspectCap.lift _ _ _ b code_attempt_l3 E3) as W3.
 assert (E4:estimate (stage4 D) (routine guestFn_attempt_l4) b).
 { refine (see _ _ _ W3 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (InspectCap.lift _ _ _ b code_attempt_l4 E4) as W4.
 assert (E5:estimate (stage5 D) (routine guestFn_attempt_l5) b).
 { refine (see _ _ _ W4 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (InspectCap.lift _ _ _ b code_attempt_l5 E5) as W5.
 assert (E6:estimate (stage6 D) (routine guestFn_attempt_l6) b).
 { refine (see _ _ _ W5 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (InspectCap.lift _ _ _ b code_attempt_l6 E6) as W6.
 assert (E7:estimate (stage7 D) (routine guestFn_attempt_l7) b).
 { refine (see _ _ _ W6 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (InspectCap.lift _ _ _ b code_attempt_l7 E7) as W7.
 assert (E8:estimate (stage8 D) (routine guestFn_verify_stateless_new_payload) b).
 { refine (see _ _ _ W7 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (InspectCap.lift _ _ _ b code_verify_stateless_new_payload E8) as W8.
 assert (E9:estimate (schedule D) Reduced.entry b).
 { refine (see _ _ _ W8 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 exact E9.
Qed.
Theorem propagated select b : top (limits select) (routine guestFn_run_attempt)=Some b ->
 StageBudget (debt (route_for select)) b.
Proof.
 intros A i G s P k o e C M.
 exact (entry_bound _ _ (run _ _ A) (set_locals FEMPTY (dec_clock (set_clock k s))) (proper_ready _ _ P)).
Qed.
