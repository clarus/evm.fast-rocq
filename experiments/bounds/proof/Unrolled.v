(** Bisection over a dyadic interval (base, base + 2^depth]. *)
From Galette Require Import Base.
From Candidate Require Import FinitePeak.
Open Scope N_scope.
Section Search.
Variable f : N -> bool.
Hypothesis increasing : forall i j,i<=j -> f i=true -> f j=true.
Definition width (d:nat) := 2^N.of_nat d.
Fixpoint locate (d:nat) (a:N) :=
 match d with
 | O => a+1
 | S n => let middle:=a+width n in
          if f middle then locate n a else locate n middle
 end.
Lemma double d : width (S d)=width d+width d.
Proof. unfold width. rewrite Nat2N.inj_succ,N.pow_succ_r by lia. lia. Qed.
Theorem least d a : f a=false -> f (a+width d)=true ->
 first (fun n=>f n=true) (locate d a).
Proof.
 revert a. induction d as [|d IH]; intros a A B.
 - change (f (a+1)=true) in B. cbn [locate]. split;[exact B|].
   intros n H. destruct (N.le_gt_cases n a);[specialize (increasing _ _ H0 H);congruence|lia].
 - rewrite double, N.add_assoc in B. cbn [locate].
   destruct (f (a+width d)) eqn:H;[apply IH;assumption|apply IH;assumption].
Qed.
Definition stopped d :=
 if f (width d) then locate d 0 else 0.
Theorem ceiling d : f 0=false -> stopped d<=width d.
Proof.
 intros A. unfold stopped. destruct (f (width d)) eqn:H;[|lia].
 exact (proj2 (least d 0 A H) _ H).
Qed.
Theorem criterion d n : f 0=false -> (stopped d<=n <-> (f (width d)=true -> f n=true)).
Proof.
 intro A. unfold stopped. destruct (f (width d)) eqn:H.
 - destruct (least d 0 A H) as [L P]. split.
   + intros B _. exact (increasing _ _ B L).
   + intros B;apply P,B;reflexivity.
 - split;[discriminate|lia].
Qed.
End Search.
