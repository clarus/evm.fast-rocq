From Galette Require Import Base Classical.
From InitE.Guest Require Import HostMemory.
From Candidate Require Import FiniteHost.
Open Scope N_scope.
Definition Relation := HostMemory -> N -> Prop.
Definition single (R:Relation) :=
 forall h n m, R h n -> R h m -> n=m.
Definition greatest (R:Relation) b :=
 (forall h k, R h k -> k <= b) /\ ((exists h, R h b) \/ forall h k, ~ R h k).
Lemma on_list (R:Relation) l : single R ->
 exists b, (forall h k, In h l -> R h k -> k <= b) /\
   ((exists h, In h l /\ R h b) \/ forall h k, In h l -> ~R h k).
Proof.
 intro H. induction l as [|x l [b [B A]]].
 - exists 0. split;[intros h k L;contradiction|right;intros h k L;contradiction].
 - destruct (classical_dec (exists k, R x k)) as [[k K]|Missing].
   + destruct A as [(h&L&T)|NA].
     * exists (N.max k b). split.
       -- intros y m [<-|Q] V;[specialize (H x k m K V);lia|specialize (B y m Q V);lia].
       -- left. destruct (N.max_dec k b) as [->| ->].
          ++ exists x;split;[left;reflexivity|exact K].
          ++ exists h;split;[right;exact L|exact T].
     * exists k. split.
       -- intros y m [<-|Q] V;[specialize (H x k m K V);lia|contradiction (NA y m Q V)].
       -- left;exists x;split;[left;reflexivity|exact K].
   + exists b. split.
     * intros y m [<-|Q] V;[exfalso;apply Missing;exists m;exact V|exact (B _ _ Q V)].
     * destruct A as [(h&L&T)|NA].
       -- left;exists h;split;[right;exact L|exact T].
       -- right. intros y m [<-|Q] V;[apply Missing;exists m;exact V|exact (NA _ _ Q V)].
Qed.
Lemma attained R : single R -> exists b, greatest R b.
Proof.
 intros U. destruct finite_host as (l&H).
 destruct (on_list R l U) as (b&B&A).
 exists b;split;[intros h k K;exact (B _ _ (H h) K)|].
 destruct A as [(h&_&T)|E];[left;exists h;exact T|right;intros h k;exact (E h k (H h))].
Qed.
Definition peak (R:Relation) :=
 if classical_dec (exists h k, R h k) then select (greatest R) else 0.
Theorem peak_spec R : single R -> greatest R (peak R).
Proof.
 intro H. unfold peak. destruct (classical_dec _) as [X|Y];[apply select_spec,attained,H|].
 split;[intros h k K;exfalso|right;intros h k K];apply Y;exists h,k;exact K.
Qed.
Lemma peak_least R b : single R -> (forall h k, R h k -> k<=b) -> peak R <= b.
Proof.
 intros U A. destruct (peak_spec _ U) as [_ [(h&H)|E]];[exact (A h _ H)|].
 unfold peak. destruct (classical_dec _) as [(h&k&H)|_];[exact (False_rect _ (E h k H))|lia].
Qed.
Definition first (P:N->Prop) n := P n /\ forall k, P k -> n <= k.
Lemma first_exists P : (exists n, P n) -> exists n, first P n.
Proof.
 intros [n L]. induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 destruct (classical_dec (exists k,k<n /\ P k)) as [(k&R&T)|E].
 - exact (IH k R T).
 - exists n;split;[exact L|]. intros k T. apply N.nlt_ge. intro R. apply E;exists k;auto.
Qed.
