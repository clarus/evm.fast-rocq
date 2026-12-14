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
From Candidate.Round Require Import Mapped Charge.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Definition Next := VM -> Prop.
Definition Result := v 64 -> VM -> Prop.
Definition never : Next := fun _=>False.
Definition any : Result := fun _ _=>True.
Implicit Types (Q T:Next) (R S:Result) (e:exp 64).
Definition holds Q R (r:option (result 64)) t :=
 match r with
 | None => Q t
 | Some (panSem.Return z) => R z t
 | Some panSem.Break | Some panSem.Continue => False
 | _ => True end.
Definition cert s p b Q R :=
 forall r t,evaluate (p,s)=(r,t) -> clock s<=b+clock t /\ holds Q R r t.
Lemma pay s p b Q R : cert s p b Q R -> clock s<=b+clock (snd (evaluate (p,s))).
Proof.
 intros A. destruct (evaluate (p,s)) as [r t] eqn:E. exact (proj1 (A _ _ E)).
Qed.
Lemma widen s p a b Q R : cert s p a Q R -> a<=b -> cert s p b Q R.
Proof. intros H D r t E. specialize (H _ _ E);split;[lia|exact (proj2 H)]. Qed.
Lemma refine_result s p a Q R T S : cert s p a Q R ->
 (forall t,Q t -> T t) -> (forall v t,R v t -> S v t) -> cert s p a T S.
Proof.
 intros H D C r t E. destruct (H _ _ E) as [A B]. split;[exact A|].
 destruct r as [[| | | |z| | ]|];cbn [holds] in *;auto.
Qed.
Lemma skip s b Q R : Q s -> cert s Skip b Q R.
Proof.
 intros A r t E. rewrite evaluate_unfold in E. injection E as H U;subst;split;[lia|exact A].
Qed.
Definition restore x s u := set_locals (res_var (locals u) (x,FLOOKUP (locals s) x)) u.
Lemma dec s x sh e p b Q R :
 (forall a,eval s e=Some a -> cert (set_var x a s) p b
   (fun t=>Q (restore x s t)) (fun v t=>R v (restore x s t))) ->
 cert s (Dec x sh e p) b Q R.
Proof.
 intros A r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [a|] eqn:B;[|injection E as U V;subst;split;[lia|exact I]].
 destruct (bool_decide _);[|injection E as U V;subst;split;[lia|exact I]].
 destruct (evaluate (p,_)) as [v u] eqn:G. injection E as U V;subst r t.
 destruct (A a eq_refl v u G) as [H D]. split;[exact H|].
 destruct v as [[]|];exact D.
Qed.
Lemma let_in s x sh e a p b Q R :
 eval s e=Some a -> cert (set_var x a s) p b
   (fun t=>Q (restore x s t)) (fun v t=>R v (restore x s t)) ->
 cert s (Dec x sh e p) b Q R.
Proof. intros H B;apply dec. intros z E;rewrite H in E;injection E as E;subst;assumption. Qed.
Lemma seq s p q a b T Q R : cert s p a T R ->
 (forall t,T t -> cert t q b Q R) ->
 cert s (Seq p q) (a+b) Q R.
Proof.
 intros A B r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[v|] u] eqn:G.
 - destruct (A _ _ G) as [H D]. injection E as U V;subst r t. split;[lia|exact D].
 - destruct (A _ _ G) as [H D]. destruct (B u D r t E). split;[lia|assumption].
Qed.
Lemma exit s p q b Q R : cert s p b never R -> cert s (Seq p q) b Q R.
Proof.
 intros A r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[v|] u] eqn:G.
 - injection E as U V;subst r t. exact (A _ _ G).
 - exact (False_rect _ (proj2 (A _ _ G))).
Qed.
Lemma invalid s p b Q R :
 (forall r t,evaluate (p,s)=(r,t) -> r=Some panSem.Error /\ clock t=clock s) -> cert s p b Q R.
Proof. intros A r t E;destruct (A _ _ E) as [-> H];split;[lia|exact I]. Qed.
Lemma split_if s e p q b Q R :
 (forall w,eval s e=Some (ValWord w) -> w<>n2w 0 -> cert s p b Q R) ->
 (eval s e=Some (ValWord (n2w 0)) -> cert s q b Q R) ->
 cert s (If e p q) b Q R.
Proof.
 intros A B r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (injection E as U V;subst;split;[lia|exact I]).
 unfold bool_decide in E. destruct (decide _) as [W|D].
 - subst. exact (B eq_refl _ _ E).
 - exact (A _ eq_refl D _ _ E).
Qed.
Definition test s e (k:bool) := eval s e=Some (ValWord (if k then n2w 1 else n2w 0)).
Lemma choose s e p q b Q R k : test s e k ->
 (k=true -> cert s p b Q R) -> (k=false -> cert s q b Q R) -> cert s (If e p q) b Q R.
Proof.
 unfold test. intros H A B. apply split_if;destruct k;intros;auto;
 match goal with J:eval _ _=_ |- _ => rewrite H in J;injection J as J;subst end;[contradiction|discriminate].
Qed.
Lemma cases s e p q b Q R k : test s e k ->
 (k=true -> cert s p b never R) -> (k=false -> cert s q b Q R) ->
 cert s (Seq (If e p Skip) q) b Q R.
Proof.
 intros H A B. destruct k.
 - apply exit. eapply choose;[exact H|exact A|discriminate].
 - replace b with (0+b) by reflexivity. eapply (seq _ _ _ _ _ (fun t=>t=s)).
   + eapply choose;[exact H|discriminate|intros;apply skip;reflexivity].
   + intros t ->. exact (B eq_refl).
Qed.
Lemma done s e a b Q R : eval s e=Some a -> R a (empty_locals s) -> cert s (panLang.Return e) b Q R.
Proof.
 intros A B r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite A in E. destruct (_ <=? _);injection E as U V;subst;split;
 cbn [holds clock empty_locals set_locals];auto;try lia.
Qed.
