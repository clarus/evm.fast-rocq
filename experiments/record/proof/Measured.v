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
From Candidate.Round Require Import Mapped Contract Invoke.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (Q T:Next) (R S:Result) (base:word 64).
Definition earned s b R v t := R v t /\ clock s<=b+clock t.
Lemma keep s p b Q R : cert s p b Q R -> cert s p b Q (earned s b R).
Proof.
 intros A r t E;destruct (A _ _ E) as [H D]. split;[exact H|].
 destruct r as [[| | | |v| | ]|];try exact D. split;assumption.
Qed.
Lemma after s f xs a S R : target s f xs a S ->
 (forall v t,S v t -> clock s<=1+a+clock t -> R v t) -> target s f xs a R.
Proof.
 intros H K args p loc ret E L r t G.
 destruct (H _ _ _ _ E L _ _ G) as [D X]. split;[exact D|].
 destruct r as [[| | | |v| | ]|];try exact X. apply K;[exact X|].
 cbn [clock set_locals dec_clock set_clock] in D;lia.
Qed.
Lemma value_call s f xs a S : target s f xs a S -> target s f xs a (earned s (1+a) S).
Proof. intro H;eapply after;[exact H|intros;split;assumption]. Qed.
Lemma check_return s p b a Q R S : cert s p a Q R -> a<=b ->
 (forall v t,R v t -> clock s<=a+clock t -> S v t) ->
 cert s p b Q S.
Proof.
 intros C D H. eapply widen;[|exact D]. eapply refine_result;[apply keep;exact C|auto|].
 intros v t [A K];apply H;assumption.
Qed.
Definition bad (r:option (result 64)) := match r with Some panSem.Error | Some panSem.TimeOut => True | _=>False end.
Lemma exceptional s p b Q R :
 (forall r t,evaluate (p,s)=(r,t) -> bad r /\ clock t=clock s) -> cert s p b Q R.
Proof.
 intros H r t E. destruct (H _ _ E) as [D A]. split;[lia|].
 destruct r as [[]|];try contradiction;exact I.
Qed.
