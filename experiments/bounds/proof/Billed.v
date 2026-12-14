(** Histogram of dynamically visited loops grouped by owning procedure.
    Repeated calls and nested loops are included in the same total. *)
From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import alist.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.pancake Require Import panLang.
From InitE.Guest Require Import GasLimit HostMemory.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Tight GlobalLoop Labels Roll.
Open Scope hol_string_scope.
Open Scope N_scope.
Fixpoint occurrences (xs:list funname) f :=
 match xs with []=>0 |x::r=>(if decide (x=f) then 1 else 0)+occurrences r f end.
Fixpoint units (m:list (funname*N)) (t:funname->N) :=
 match m with []=>0 |(f,p)::r=>p*t f+units r t end.
Fixpoint lookup_sum (m:list (funname*N)) (x:funname) :=
 match m with []=>0 |(f,p)::r=>(if decide (x=f) then p else 0)+lookup_sum r x end.
Lemma covers m x p : In (x,p) m -> p<=lookup_sum m x.
Proof.
 induction m as [|[f q] r IH];[contradiction|].
 cbn [lookup_sum]. intros [H|H].
 - injection H as -> ->. destruct (decide (x=x));[lia|congruence].
 - specialize (IH H);lia.
Qed.
Lemma pays x : price x<=lookup_sum menu x.
Proof.
 unfold price. destruct (ALOOKUP menu x) eqn:E;[apply covers,ALOOKUP_In,E|lia].
Qed.
Lemma zero m : units m (occurrences [])=0.
Proof. induction m as [|[f q] r IH];[reflexivity|]. cbn [units]. rewrite IH. change (q*0+0=0). lia. Qed.
Lemma add m x xs : units m (occurrences (x::xs))=lookup_sum m x+units m (occurrences xs).
Proof.
 induction m as [|[f q] r IH];[reflexivity|].
 cbn [units lookup_sum]. rewrite IH. cbn [occurrences].
 destruct (decide (x=f));nia.
Qed.
Lemma weighed xs : weight xs<=units menu (occurrences xs).
Proof.
 induction xs as [|x xs IH];[rewrite zero;reflexivity|].
 rewrite add. cbn [weight]. pose proof (pays x);lia.
Qed.
Lemma increase m t u :
 (forall f c, In (f,c) m -> t f<=u f) -> units m t <= units m u.
Proof.
 induction m as [|[f q] r IH];[intros;reflexivity|].
 intro H. cbn [units]. apply N.add_le_mono.
 - apply N.mul_le_mono_l. exact (H f q (or_introl eq_refl)).
 - apply IH. intros g c G. exact (H g c (or_intror G)).
Qed.
Definition Histogram (bound:funname->N) :=
 forall i, declaredGasLimit i <= 200000000 ->
 forall s, ready i s ->
 forall k out events, coveredOutcome out -> Minimal s entryName k out events ->
 exists cutoff, forall n, (cutoff<=n)%nat ->
 forall f c, In (f,c) menu -> occurrences (names s k n) f <= bound f.
Theorem source bound : Histogram bound -> EntryBudget (1374869 + units menu bound).
Proof.
 intro H. apply Roll.loop_budget. intros i G s R k o e C M.
 destruct (H _ G _ R _ _ _ C M) as (d&D).
 exists d. intros n N. eapply N.le_trans;[exact (sound_prices i _ _ _ R)|].
 eapply N.le_trans;[apply weighed|apply increase,D,N].
Qed.
Lemma stretch m n : units m (fun _=>n)=units m (fun _=>1)*n.
Proof.
 induction m as [|[f q] r IH];[reflexivity|].
 cbn [units]. rewrite IH,N.mul_add_distr_r,N.mul_1_r;reflexivity.
Qed.
Theorem total_rate : units menu (fun _=>1)=1688541.
Proof. vm_compute;reflexivity. Qed.
Theorem flat n : Histogram (fun _=>n) -> EntryBudget (1374869+1688541*n).
Proof. intro H. apply source in H. rewrite stretch,total_rate in H. exact H. Qed.
Definition groups (a b c:N) (f:funname) :=
 if decide (f=strlit "run_frames") then a else
 if decide (f=strlit "execute_block") then b else c.
Lemma distribute m a b c :
 units m (groups a b c)=
 units m (groups 1 0 0)*a+units m (groups 0 1 0)*b+units m (groups 0 0 1)*c.
Proof.
 induction m as [|[f q] r IH];[reflexivity|].
 cbn [units]. rewrite IH.
 unfold groups. destruct (decide (f=strlit "run_frames"));[|destruct (decide (f=strlit "execute_block"))];nia.
Qed.
Theorem three a b c : units menu (groups a b c)=1367253*a+233505*b+87783*c.
Proof.
 rewrite distribute. assert (A: units menu (groups 1 0 0)=1367253) by (vm_compute;reflexivity).
 assert (B: units menu (groups 0 1 0)=233505) by (vm_compute;reflexivity).
 assert (C: units menu (groups 0 0 1)=87783) by (vm_compute;reflexivity).
 rewrite A,B,C;reflexivity.
Qed.
