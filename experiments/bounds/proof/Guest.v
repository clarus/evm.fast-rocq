(** Building source clock summaries by checked lookup, independent of order.
    Later passes can fill missing callees, but a cycle cannot justify itself. *)
From Galette Require Import Base.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem.
From Candidate Require Import Source.
Open Scope N_scope.
Open Scope hol_string_scope.
Fixpoint install (ds : list (decl 64)) (env : Env) : Env :=
 match ds with
 | [] => env
 | Function f :: ds => install ds
   (FUPDATE env (name f,(params f,(body f,fun_decl_return f))))
 | _ :: ds => install ds env
 end.
Theorem install_correct {F} ds (s u : state 64 F) :
 evaluate_decls s ds = Some u -> code u = install ds (code s).
Proof.
 revert s; induction ds as [|d ds IH]; intros s E.
 - inversion E; reflexivity.
 - destruct d; cbn [evaluate_decls] in E;
   repeat match type of E with
   | context[match ?z with _ => _ end] => destruct z; try discriminate
   end; exact (IH _ E).
Qed.

Definition extend (env : Env) (t : Table) (f : funname) : Table :=
 match FLOOKUP env f with
 | None => t
 | Some (_, (p,_)) =>
   match charge t p with
   | None => t
   | Some b => fun g => if decide (f = g) then Some b else t g
   end
 end.
Theorem extend_sound {F} env t f :
 @Sound F env t -> @Sound F env (extend env t f).
Proof.
 intro H; unfold extend.
 destruct (FLOOKUP env f) as [[ps [p r]]|] eqn:G; [|exact H].
 destruct (charge t p) as [b|] eqn:C; [|exact H].
 intros g n. destruct (decide (f=g)) as [E|E]; [subst g|exact (H g n)].
 intros B args q loc ret Hq. injection B as B; subst n.
 unfold lookup_code in Hq. rewrite G in Hq.
 destruct (_ && _)%bool; inversion Hq; subst.
 eapply charge_sound; eassumption.
Qed.
Definition build (env : Env) (fs : list funname) := fold_left (extend env) fs (fun _ => None).
Theorem build_sound {F} env fs : @Sound F env (build env fs).
Proof.
 assert (H : @Sound F env (fun _ => None)) by (intros f b E; discriminate).
 unfold build. generalize dependent (fun _ : funname => @None N).
 induction fs as [|x xs IH]; intros t H. exact H.
 apply IH,extend_sound,H.
Qed.
Definition summary (env : Env) (t : Table) (f : funname) : option N :=
 match FLOOKUP env f with Some (_, (p,_)) => charge t p | None => None end.
Theorem body_cost {F} env fs f b ps p r :
 FLOOKUP env f = Some (ps,(p,r)) ->
 summary env (build env fs) f = Some b -> @Cost F env p b.
Proof.
 intros G. unfold summary. rewrite G.
 apply charge_sound,build_sound.
Qed.
