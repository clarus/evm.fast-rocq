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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration Affine Access HeaderRange LastDigit QuietRead TablesRead TableTouch TableRange Meter FiniteWalk Scoped Carried.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition rate a i s := 1+room (observed s (order_at a i)) 8.
Lemma loop a i c x sh p b :
 motion unitUp i (DecCall x sh item [a;ref i] p)=Some true ->
 motion unitUp c (DecCall x sh item [a;ref i] p)=Some false ->
 clean (DecCall x sh item [a;ref i] p) ->
 (forall s t,proper s->evaluate (DecCall x sh item [a;ref i] p,s)=(None,t)->agrees a s t) ->
 Meter.finite (DecCall x sh item [a;ref i] p) b ->
 scoped (frame a i c) (While (TableRange.test i c) (DecCall x sh item [a;ref i] p)) (slots 8*(1+b)).
Proof.
 intros M A R X B.
 eapply (Scoped.loop _ (frame a i c) _ _ (rate a i));[| |exact B].
 - intros s _ J;split;[exact J|apply room_cap;lia].
 - intros s C J G _;split;[unfold rate;lia|].
   intros t [_ (r&E&K)] _.
   destruct (live _ _ _ _ J G) as (j&n&I&N&D&L).
   pose proof (proj1 (MotionProof.sound _ _ _ _ M _ (dec_clock s) _ _ I E
     ltac:(destruct r as [[]|];try contradiction;exact Logic.I))) as U;subst r.
   assert (Y:gives (dec_clock s) (field_at a 24) (W n)).
   { unfold gives,dec_clock;rewrite eval_set_clock;exact D. }
   pose proof (TableRange.step a i c (dec_clock s) t _ M A R X
     (fun _ _ _ _=> TableTouch.called _ _ _ _ _ _ _ _ _) C
     (ex_intro _ j (ex_intro _ n (conj I (conj N (conj Y L))))) E) as [F H].
   split;[exact F|unfold rate,observed in *;unfold dec_clock in H;rewrite eval_set_clock in H;exact H].
Qed.
Definition header a i c p q := Dec c One (field_at a 24)
 (Dec i One (lit 0) (Seq (While (TableRange.test i c) p) q)).
Lemma begin a i c p b : i<>c ->
 (forall s v w, eval s a=eval (set_var i v (set_var c w s)) a) ->
 scoped (frame a i c) p b -> Meter.finite (Dec c One (field_at a 24) (Dec i One (lit 0) p)) b.
Proof.
 intros D A X.
 eapply (no_test (fun _=>True));[auto|].
 eapply (Scoped.dec _ (fun s=>exists t w,s=set_var c w t /\ eval t (field_at a 24)=Some w)).
 - intros s v _ G;exists s,v;auto.
 - eapply (Scoped.dec _ (frame a i c)).
   + intros s v (t&w&->&G) E. change (Some (V (W 0))=Some v) in E. injection E as E;subst v.
     split;[exists 0;split;[apply WordData.local|lia]|].
     rewrite <- (field_eq t (set_var i (V (W 0)) (set_var c w t)) a a 24 eq_refl eq_refl eq_refl (A t (V (W 0)) w)).
     rewrite G. cbn [set_var set_locals locals].
     rewrite !FLOOKUP_UPDATE. destruct (decide _);[contradiction|].
     destruct (decide _);[reflexivity|contradiction].
   + exact X.
Qed.
Lemma global x p : clean p -> forall s t,proper s -> evaluate (p,s)=(None,t) ->
 agrees (Var Global x) s t.
Proof. intros A s t C E;unfold agrees;cbn [eval];rewrite (proj2 (A _ _ _ C E));reflexivity. Qed.
Lemma local x p : Carried.keeps x p -> forall s t,proper s -> evaluate (p,s)=(None,t) ->
 agrees (ref x) s t.
Proof. intros A s t _ E;symmetry;exact (A _ _ E). Qed.
Lemma distinct x i c : i<>x -> c<>x ->
 forall s v w,eval s (ref x)=eval (set_var i v (set_var c w s)) (ref x).
Proof.
 intros H K s v w. cbn [ref eval]. rewrite (Carried.other _ _ _ _ H),(Carried.other _ _ _ _ K);reflexivity.
Qed.
