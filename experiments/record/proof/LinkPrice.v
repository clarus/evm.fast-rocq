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
From Candidate.Round Require Import Mapped WordData Access Octets Cyclic FiniteWalk Projected Link LinkInverse LinkFrame LinkMatch Buffers Meter.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (m:bool) (w z b:word 64).
Lemma forced m a s t u x :
 locked m a s -> locked m a t -> stamp m a s x -> stamp m a t x ->
 hit m s u -> done guard (trace m) t ->
 exists v y,hit m t v /\ stamp m a u y /\ stamp m a v y.
Proof.
 intros P Q [_ [_ H]] [_ [K J]] F R.
 destruct (live _ _ (proj1 F)) as [w [W _]].
 assert (T:has n w t) by (unfold has in *;congruence).
 destruct (LinkInverse.shape _ _ _ _ W F) as [b [z [C E]]].
 pose proof (LinkMatch.copy _ _ _ _ _ _ _ P Q W T C) as D.
 destruct (narrow _ _ _ _ _ _ P C) as [y [Y [Z L]]].
 exists (arrive m t b w z),y. split.
 - split;[exact (live_again _ _ _ _ W T (proj1 F) R)|].
   exists None;split;[exact (execute _ _ _ _ _ T K D)|exact I].
 - subst u;split;[split;[exact Y|split;assumption]|].
   split;[exact Y|split;[apply remember_parent|]].
   pose proof (arrived m s b w z) as U. unfold has in U.
   rewrite <- L,U. apply arrived.
Qed.
Theorem cost m : Meter.finite (While guard (trace m)) 31104957930.
Proof.
 apply (limited guard (trace m) 0 width (locked m) (stamp m)).
 - apply promote,from_cost;apply (charge_sound installed _ none_ok). destruct m;reflexivity.
 - intros s P;split;[exact P|repeat split;reflexivity].
 - exact (successor m).
 - intros a s x [H _];exact H.
 - exact (forced m).
Qed.
