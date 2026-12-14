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
From Candidate.Round Require Import Mapped Meter Progress FiniteWalk Projected Echo Orbit Allowances.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Stdlib Require Import List.
Import ListNotations.
Section Distinct.
Context (e:exp 64) (p:prog 64).
Lemma earlier s n : moves e p s n -> forall t m,moves e p t m ->erase s=erase t -> (n<=m)%nat.
Proof.
 intros M. induction M as [|s u n D T M IH];intros a m K E;[lia|].
 destruct (together _ _ _ _ _ E T (finished _ _ _ _ K)) as [v [G B]].
 destruct K as [t _ F|t z m _ C R];[exfalso;exact (F v G)|].
 pose proof (unique _ _ _ _ _ C G) as H;subst z.
 specialize (IH v m R B);lia.
Qed.
Lemma same s n t m : moves e p s n -> moves e p t m ->erase s=erase t ->n=m.
Proof.
 intros A B H. pose proof (earlier _ _ A _ _ B H).
 pose proof (earlier _ _ B _ _ A (eq_sym H));lia.
Qed.
Definition follows a (l:list VM) := forall v,In v l->path e p a v.
Definition shorter (l:list VM) n := forall v,In v l ->exists m,(m<n)%nat /\ moves e p v m.
Lemma trace s n : moves e p s n -> exists l:list VM,
 length l=S n /\ follows s l /\ shorter l (S n) /\ NoDup (List.map erase l).
Proof.
 intros M. induction M as [s D H|s u n D T M [l [L [F [S0 A]]]]].
 - exists [s];split;[reflexivity|]. split.
   + intros v [<-|U];[constructor|contradiction].
   + split;[|repeat constructor;cbn;tauto]. intros v [<-|U];[|contradiction].
     exists O;split;[lia|constructor;assumption].
 - assert (Z:moves e p s (S n)) by (econstructor;eassumption).
   exists (s::l);split;[cbn;congruence|]. split.
   + intros v [<-|I];[constructor|eapply next;[exact T|apply F,I]].
   + split.
     * intros v [<-|I];[exists (S n);split;[lia|exact Z]|].
       destruct (S0 v I) as [k [K P]]. exists k;split;[lia|exact P].
     * constructor;[|exact A]. intro X. apply in_map_iff in X as [v [V I]].
       destruct (S0 v I) as [k [K P]]. pose proof (same _ _ _ _ P Z V);lia.
Qed.
Definition image_bound (a:VM) (n:N) :=
 exists f:VM->N,
 (forall u,path e p a u -> f u<n) /\
 (forall u v,path e p a u -> path e p u v -> f u=f v -> erase u=erase v).
Lemma injective a f l :
 (forall u v,path e p a u -> path e p u v -> f u=f v -> erase u=erase v) ->
 follows a l-> NoDup (List.map erase l)->NoDup (List.map (f:VM->N) l).
Proof.
 intros H. induction l as [|v l IH];intros F X;[constructor|].
 inversion X as [|? ? J Q];subst. constructor.
 - intro K;apply in_map_iff in K as [w [E I]]. apply J.
   apply in_map_iff;exists w;split;[|exact I].
   pose proof (F w (or_intror I)) as W. pose proof (F v (or_introl eq_refl)) as V.
   destruct (Orbit.linear _ _ a w v W V);[apply H|symmetry;apply H];auto.
 - apply IH;[intros z I;apply F;right;exact I|exact Q].
Qed.
Theorem limited n : (forall s, proper s->image_bound s n) -> Allowances.enough (While e p) n.
Proof.
 intros H s k P M. destruct (H s P) as (f&B&I). destruct (trace s k M) as (l&L&F&_&D).
 pose proof (injective _ _ _ I F D) as A.
 assert (U:incl (List.map f l) (List.map N.of_nat (seq 0 (N.to_nat n)))).
 { intros x X;apply in_map_iff in X as [w [<- W]].
   apply in_map_iff. exists (N.to_nat (f w));split;[apply N2Nat.id|].
   pose proof (B w (F w W));apply in_seq;lia. }
 pose proof (NoDup_incl_length A U) as J;rewrite !length_map,length_seq,L in J;lia.
Qed.
End Distinct.
