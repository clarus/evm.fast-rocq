(** Split a source run into its acyclic prefix and one bill per actual loop iteration. *)
From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem.
From Candidate Require Import Source Guest.
Open Scope N_scope.
Definition Rate := funname -> N.
Fixpoint base (t : Rate) (p:prog 64) : N :=
 match p with
 | Dec _ _ _ a => base t a
 | Seq a b => base t a + base t b
 | If _ a b => N.max (base t a) (base t b)
 | Call k f _ => 1+t f+
     match k with Some (_,Some (_,(_,q))) => base t q | _ => 0 end
 | DecCall _ _ f _ a => 1+t f+base t a
 | Tick => 1
 | _ => 0 end.
Fixpoint iterations (t:Rate) (p:prog 64) : list N :=
 match p with
 | Dec _ _ _ a | DecCall _ _ _ _ a => iterations t a
 | Seq a b | If _ a b => iterations t a ++ iterations t b
 | Call (Some (_,Some (_,(_,q)))) _ _ => iterations t q
 | While _ q => (1+base t q)::iterations t q
 | _ => [] end.
Definition valid (env:Env) t :=
 forall f xs p ret, FLOOKUP env f = Some (xs,(p,ret)) -> base t p <= t f.
Definition conforms (t:Rate) (d:decl 64) :=
 match d with Function f => base t (body f) <=? t (name f) | _ => true end.
Lemma all_installed t ds : forallb (conforms t) ds = true ->
 forall env, valid env t -> valid (install ds env) t.
Proof.
 induction ds as [|d ds IH]; [auto|]. cbn [forallb].
 rewrite Bool.andb_true_iff. intros [G A] env H.
 destruct d;cbn [install];apply IH;try assumption.
 intros nm xs p ret E. rewrite FLOOKUP_UPDATE in E.
 destruct (decide _) as [X|X]; [subst|eapply H;eassumption].
 injection E as <- <- <-. apply N.leb_le. exact G.
Qed.
Lemma priced_lookup t env f (args:list (v 64)) p loc ret :
 valid env t -> lookup_code env f args = Some (p,(loc,ret)) -> base t p <= t f.
Proof.
 intros H G. unfold lookup_code in G.
 destruct (FLOOKUP env f) as [[ps [q r]]|] eqn:E;try discriminate.
 destruct (_ && _)%bool;inversion G; subst. exact (H _ _ _ _ E).
Qed.
Definition extend_price (env:Env) (t:Rate) (f:funname) : Rate :=
 match FLOOKUP env f with None => t | Some (_, (p,_)) =>
 let n := base t p in fun g => if decide (f = g) then n else t g end.
Definition propose (env:Env) names :=
 fold_left (extend_price env) names (fun _ => 0).
Definition row (env:Env) (t:Rate) f :=
 match FLOOKUP env f with None => (0,[]) | Some (_, (p,_)) =>
  (base t p, iterations t p) end.
