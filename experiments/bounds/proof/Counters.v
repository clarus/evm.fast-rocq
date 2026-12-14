(** Bounded observation of the original recursive calls. Fuel bounds the depth
    of this observer. It never sets the simulated clock. *)
From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Source Fees.
Open Scope N_scope.
Local Open Scope fmap_scope.
From Candidate Require Import Tour Visit Guest.
Definition bounded (t mx:Rate) f p :=
 forallb (fun x => x <=? mx f) (iterations t p) = true.
Definition admitted_body (t mx:Rate) (d:decl 64) :=
 match d with Function f => forallb (fun x => x <=? mx (name f)) (iterations t (body f)) | _ => true end.
Definition complete t mx (env:Env) :=
 forall f xs p ret, FLOOKUP env f = Some (xs,(p,ret)) -> bounded t mx f p.
Lemma install_max t mx ds : forallb (admitted_body t mx) ds = true ->
 forall env, complete t mx env -> complete t mx (install ds env).
Proof.
 induction ds as [|d ds IH]; [auto|]. cbn [forallb].
 rewrite Bool.andb_true_iff. intros [G A] env H.
 destruct d;cbn [install];apply IH;try assumption.
 intros nm xs p ret E. rewrite FLOOKUP_UPDATE in E.
 destruct (decide _) as [X|X]; [subst|eapply H;eassumption].
 injection E as <- <- <-. exact G.
Qed.
Definition locally_priced (t mx:Rate) (x:Entry) := 1+base t (snd x) <= mx (fst x).
Section Survey.
Context {F : Type} (t mx:Rate).
Implicit Types (s u : state 64 F) (p q : prog 64).
Lemma still_complete p s r u :
 evaluate (p,s) = (r,u) -> complete t mx (code s) -> complete t mx (code u).
Proof. intros E H. rewrite (same_code _ _ _ _ _ E eq_refl). exact H. Qed.
Lemma by_name f env (args:list (v 64)) p loc ret :
 complete t mx env -> lookup_code env f args = Some (p,(loc,ret)) -> bounded t mx f p.
Proof.
 intros H G. unfold lookup_code in G.
 destruct (FLOOKUP env f) as [[ps [q r]]|] eqn:E;try discriminate.
 destruct (_ && _)%bool;inversion G; subst. exact (H _ _ _ _ E).
Qed.
Ltac follow_call :=
 unfold invoke; destruct (OPT_MMAP _ _) as [args|]; [|constructor];
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L; [|constructor];
 destruct (_ =? 0); [constructor|];
 match goal with |- context [evaluate (?p,?v)] =>
   destruct (evaluate (p,v)) as [r u] eqn:E
 end.
Lemma priced n : forall owner p s, complete t mx (code s) -> bounded t mx owner p ->
 Forall (locally_priced t mx) (walk n owner p s).
Proof.
 induction n as [|n IH]; intros owner p s C D;[constructor|].
 destruct p as [|x sh e q| | | | | |p q|e p q|e p| | |k f xs|x sh f xs p| | | | | | |];
 cbn [walk];try constructor; try solve [constructor].
 - destruct (eval s e) as [v|];[|constructor]. destruct (bool_decide _);[apply IH;assumption|constructor].
 - unfold bounded in D. cbn [iterations] in D. rewrite forallb_app,Bool.andb_true_iff in D.
   apply Forall_app. split;[apply IH;[exact C|exact (proj1 D)]|].
   destruct (evaluate (p,s)) as [[r|] u] eqn:E;[constructor|].
   apply IH;[exact (still_complete _ _ _ _ E C)|exact (proj2 D)].
 - unfold bounded in D. cbn [iterations] in D. rewrite forallb_app,Bool.andb_true_iff in D.
   destruct (eval s e) as [[[w]| | ]|];try constructor.
   destruct (negb _);apply IH;try exact C;[exact (proj1 D)|exact (proj2 D)].
 - destruct (eval s e) as [[[w]| | ]|];try constructor.
   destruct (negb _);[|constructor]. destruct (_ =? 0);[constructor|].
   pose proof D as A. unfold bounded in A. cbn [iterations forallb] in A.
   apply Bool.andb_true_iff in A as [B H]. apply N.leb_le in B.
   constructor;[exact B|]. apply Forall_app. split;[apply IH;assumption|].
   destruct (evaluate (p,dec_clock s)) as [[[| | | | | | ]|] u] eqn:E;try constructor.
   all:
   apply IH;[exact (still_complete _ _ _ _ E C)|exact D].
 - follow_call. apply Forall_app. split;[apply IH;[exact C|eapply by_name;eassumption]|].
   destruct r as [[| | | | |id v| ]|];try constructor.
   destruct k as [[rv [[d [x p]]|]]|];try constructor.
   destruct (bool_decide _); [|constructor]. destruct (FLOOKUP _ _);[|constructor].
   destruct (_ && _)%bool;[apply IH;[exact (still_complete _ _ _ _ E C)|exact D]|constructor].
 - follow_call. apply Forall_app. split;[apply IH;[exact C|eapply by_name;eassumption]|].
   destruct r as [[| | | |v| | ]|];try constructor.
   destruct (_ && _)%bool;[apply IH;[exact (still_complete _ _ _ _ E C)|exact D]|constructor].
Qed.
End Survey.
