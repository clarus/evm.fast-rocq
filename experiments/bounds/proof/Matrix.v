(** Joining small ROM checks without trusting the search code. *)
From Galette Require Import Base.
From Candidate Require Import Flow Intervals Slice Tolls Accounting Rates NativeReserve.
Open Scope N_scope.

Definition entries := list Row3.
Definition good (xs : entries) := forallb (test rates floorAt) xs = true.
Lemma merged l m : good l -> good m -> good (l++m).
Proof. unfold good. rewrite forallb_app. intros -> ->;reflexivity. Qed.
Definition edgeRow := (Event*N)%type.
Definition amount (l : list edgeRow) :=
 fold_right (fun k a => snd k + a) 0 l.
Definition containsRow (xs : entries) pc len b :=
 existsb (fun row => let '(p,(n,c)) := row in
   (p =? pc) && (n =? len) && (c =? b)) xs.
Definition valid (xs : entries) (k : edgeRow) :=
 let '(e,c) := k in
 existsb (fun row => let '(p,(n,b)) := row in
   (p =? destination e) && (n =? bytes e) && (toll floorAt (origin e) b =? c)) xs.
Lemma numeric xs pc len b :
 good xs -> containsRow xs pc len b = true ->
 revised rates floorAt pc len = b.
Proof.
 intros G H. unfold containsRow in H. apply existsb_exists in H.
 destruct H as ([p [n c]]&I&E). rewrite !Bool.andb_true_iff,!N.eqb_eq in E.
 destruct E as [[-> ->] ->]. exact (row_price _ _ _ _ _ _ G I).
Qed.
Lemma priced_edge xs e c :
 good xs -> valid xs (e,c) = true -> chargeEdge rates floorAt e = c.
Proof.
 intros G H. cbn [valid] in H. apply existsb_exists in H.
 destruct H as ([p [n b]]&I&E). rewrite !Bool.andb_true_iff,!N.eqb_eq in E.
 destruct E as [[-> ->] <-]. unfold chargeEdge. rewrite (row_price _ _ _ _ _ _ G I).
 reflexivity.
Qed.
Definition certifiedEdges (edgeList : list edgeRow) :=
 forall e c, In (e,c) edgeList -> chargeEdge rates floorAt e = c.
Lemma prices_valid xs l :
 good xs -> forallb (valid xs) l = true -> certifiedEdges l.
Proof.
 intros G E e c H. rewrite forallb_forall in E. exact (priced_edge _ e c G (E _ H)).
Qed.
Definition allowed (l : list edgeRow) (k : edgeRow) := In k l.
Lemma priced_path l v :
 certifiedEdges l -> Forall (allowed l) v ->
 total rates floorAt (map fst v) = amount v.
Proof.
 intros H A. induction A as [|[e c] l' I A IH]; [reflexivity|].
 change (chargeEdge rates floorAt e + total rates floorAt (map fst l') = c + amount l').
 rewrite (H e c I),IH. reflexivity.
Qed.
Theorem use_matrix xs l v pc len b n :
 good xs -> certifiedEdges l -> containsRow xs pc len b = true ->
 Forall (allowed l) v ->
 Run rates floorAt pc (region pc len) n (map fst v) ->
 n <= b + amount v.
Proof.
 intros G C E V R. pose proof (amortized _ _ _ _ _ _ R) as A.
 unfold revised in *. rewrite <- (numeric _ _ _ _ G E), <- (priced_path _ _ C V). exact A.
Qed.
Lemma repeat_cost e c n : amount (repeat (e,c) n) = N.of_nat n * c.
Proof.
 induction n; [reflexivity|]. change (c+amount (repeat (e,c) n)=N.of_nat (S n)*c).
 rewrite IHn,Nat2N.inj_succ,N.mul_succ_l. lia.
Qed.
Lemma use_single xs pc len b x y m c k n :
 good xs -> containsRow xs pc len b = true ->
 valid xs (cut x y m,c) = true ->
 Run rates floorAt pc (region pc len) n (repeat (cut x y m) k) ->
 n <= b + N.of_nat k * c.
Proof.
 intros G B P H. pose proof (priced_edge _ _ _ G P) as E.
 pose proof (amortized _ _ _ _ _ _ H) as L. rewrite <- (numeric _ _ _ _ G B).
 eapply N.le_trans; [exact L|]. apply N.add_le_mono_l.
 clear H L. induction k; [reflexivity|]. cbn [repeat]. rewrite Nat2N.inj_succ,N.mul_succ_l.
 change (chargeEdge rates floorAt (cut x y m) + total rates floorAt (repeat (cut x y m) k) <= N.of_nat k * c + c).
 rewrite E; lia.
Qed.
