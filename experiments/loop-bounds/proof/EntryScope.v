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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances.
Implicit Types (r z:option (result 64)).
Implicit Types (A:Sample) (e:exp 64).

From Candidate.Round Require Import CheckCode Bindings.
Definition estimate D := spent (inspect D).
Lemma see D m : quiet D -> fits D m ->
 forall p b,top m p=Some b->estimate D p b.
Proof.
 intros Z M. fix IH 1. intros p b H s L.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f xs|x sh f xs q| | | | | | |];
 cbn [inspect];try apply N.le_0_l;cbn [top] in H.
 - exact (declared _ _ _ _ _ _ (IH q b H) s L).
 - destruct (top m p) as [a|] eqn:A,(top m q) as [c|] eqn:C;try discriminate H.
   injection H as H. subst b. exact (Boundaries.sequence _ _ _ _ _ (IH p a A) (IH q c C) s L).
 - destruct (top m p) as [a|] eqn:A,(top m q) as [c|] eqn:C;try discriminate H.
   injection H as H. subst b. exact (Boundaries.branch _ _ _ _ _ _ (IH p a A) (IH q c C) s L).
 - unfold quiet in Z;rewrite Z;apply N.le_0_l.
 - exact (Boundaries.probe _ _ _ _ _ _ M H s L).
 - destruct (m f) as [a|] eqn:A,(top m q) as [c|] eqn:C;try discriminate H.
   injection H as H. subst b.
   exact (Boundaries.binding _ _ _ _ _ _ _ _ _ _ M A (IH q c C) s L).
Qed.
Lemma lift D f fn b : FLOOKUP installed f=Witness.binding fn -> estimate D (routine fn) b ->
 fits (above D f) (InspectCap.one f b).
Proof.
 intros B H g a Y args p loc ret L s C. unfold InspectCap.one in Y. cbn [calls above].
 destruct (decide _) as [X|X];[|apply N.le_0_l]. injection Y as Y. subst g a.
 unfold lookup_code in L. rewrite B in L.
 destruct fn;try discriminate L. unfold Witness.binding in L.
 destruct (_ && _)%bool in L;[|discriminate L]. injection L as F U K. subst p. exact (H s C).
Qed.

Theorem entry_bound D b : estimate D (routine guestFn_run_attempt) b ->
 estimate (schedule D) Reduced.entry b.
Proof.
 intros H.
 pose proof (lift _ _ _ b code_run_attempt H) as W0.
 assert (E1:estimate (stage1 D) (routine guestFn_attempt_l1) b).
 { refine (see _ _ _ W0 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (lift _ _ _ b code_attempt_l1 E1) as W1.
 assert (E2:estimate (stage2 D) (routine guestFn_attempt_l2) b).
 { refine (see _ _ _ W1 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (lift _ _ _ b code_attempt_l2 E2) as W2.
 assert (E3:estimate (stage3 D) (routine guestFn_attempt_l3) b).
 { refine (see _ _ _ W2 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (lift _ _ _ b code_attempt_l3 E3) as W3.
 assert (E4:estimate (stage4 D) (routine guestFn_attempt_l4) b).
 { refine (see _ _ _ W3 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (lift _ _ _ b code_attempt_l4 E4) as W4.
 assert (E5:estimate (stage5 D) (routine guestFn_attempt_l5) b).
 { refine (see _ _ _ W4 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (lift _ _ _ b code_attempt_l5 E5) as W5.
 assert (E6:estimate (stage6 D) (routine guestFn_attempt_l6) b).
 { refine (see _ _ _ W5 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (lift _ _ _ b code_attempt_l6 E6) as W6.
 assert (E7:estimate (stage7 D) (routine guestFn_attempt_l7) b).
 { refine (see _ _ _ W6 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (lift _ _ _ b code_attempt_l7 E7) as W7.
 assert (E8:estimate (stage8 D) (routine guestFn_verify_stateless_new_payload) b).
 { refine (see _ _ _ W7 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 pose proof (lift _ _ _ b code_verify_stateless_new_payload E8) as W8.
 assert (E9:estimate (schedule D) Reduced.entry b).
 { refine (see _ _ _ W8 _ _ _);[reflexivity|]. change (Some (b+0)=Some b). now rewrite N.add_0_r. }
 exact E9.
Qed.
Theorem budget D b : estimate D (routine guestFn_run_attempt) b -> StageBudget (debt D) b.
Proof.
 intros A i G s P k o e C M. exact (entry_bound _ _ A _ (Seen.start _ _ _ _ _ G P C M)).
Qed.
