From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import BufferCost.
Definition loop_rate e p (b:option N) :=
 match plan e p,b with
 | Some _,Some n => Some (last*(1+n)) | _,_ => None end.
Definition plain_call (t:Table) f xs :=
 match buffers f xs with Some n => Some (1+n) | None => enter (t f) end.
Fixpoint infer (t:Table) (p:prog 64) : option N :=
 match p with
 | Dec _ _ _ a => infer t a
 | Seq a b => joinCost N.add (infer t a) (infer t b)
 | If _ a b => joinCost N.max (infer t a) (infer t b)
 | While e q => loop_rate e q (infer t q)
 | Call (Some (_,Some _)) _ _ => None
 | Call (Some (None,None)) f xs => plain_call t f xs
 | Call _ f _ => enter (t f)
 | DecCall _ _ f _ a => joinCost N.add (enter (t f)) (infer t a)
 | Tick => Some 1
 | _ => Some 0 end.
Local Opaque installed.
Section Price.
Context {F : Type}.
Lemma loop_cost e q a :
 (forall b, a=Some b -> @Cost F installed q b) ->
 forall n, loop_rate e q a = Some n -> @Cost F installed (While e q) n.
Proof.
 intros A n. unfold loop_rate. destruct (plan e q) as [c|] eqn:C;[|intro Y;discriminate Y].
 destruct a as [b|];[|intro Y;discriminate Y]. intro H;injection H as H;subst.
 intros s S. apply N.le_trans with (m:=credit c q s*(1+b)+clock (snd (evaluate (While e q,s)))).
 - eapply counted;[exact counting|exact (A _ eq_refl)|exact S|].
   unfold counts. rewrite C;reflexivity.
 - apply N.add_le_mono_r. exact (N.mul_le_mono_r _ _ (1+b) (credit_cap c q s)).
Qed.
Lemma no_handler t k f xs b : @Sound F installed t -> enter (t f) = Some b ->
 (match k with Some (_,Some _) => False | _ => True end) ->
 @Cost F installed (Call k f xs) b.
Proof.
 intros S A K. destruct (t f) as [a|] eqn:T;[|discriminate A].
 injection A as A;subst. eapply call_bound;[exact S|assumption|assumption].
Qed.
Lemma one_call t f xs b : @Sound F installed t -> plain_call t f xs=Some b ->
 @Cost F installed (Call (Some (None,None)) f xs) b.
Proof.
 intros S. unfold plain_call. destruct (buffers _ _) as [n|] eqn:C.
 - intro H;injection H as H;subst;apply buffer_sound;assumption.
 - intro G. exact (no_handler _ (Some (None,None)) f xs _ S G I).
Qed.
Theorem infer_sound t : @Sound F installed t ->
 forall p b, infer t p=Some b -> @Cost F installed p b.
Proof.
 intro S. induction p as [|x sh e q IH| | | | | |u IHu w IHw|e u IHu w IHw|e q IH| | |
 k f xs|x sh f xs q IH| | | | | | |]; intros b E; cbn [infer] in E.
 all: try solve [injection E as E;subst;apply zero_cost;exact I].
 - apply dec_bound;auto.
 - destruct (infer t u) as [a|],(infer t w) as [c|]; inversion E; subst. apply compose;auto.
 - destruct (infer t u) as [a|],(infer t w) as [c|]; inversion E; subst. apply Source.choose;auto.
 - exact (loop_cost _ _ _ IH _ E).
 - destruct k as [[[[rk rt]|] [[id [v q]]|]]|];try discriminate E.
   all: first [apply (one_call t);assumption|apply (no_handler t);[exact S|exact E|exact I]].
 - destruct (t f) as [a|] eqn:G; destruct (infer t q) as [c|]; inversion E; subst.
   eapply dec_call_bound; [exact S|exact G|auto].
 - injection E as E;subst;intros s _. rewrite evaluate_unfold;cbn [evaluate_body].
   destruct (clock s =? 0);cbn [snd clock set_locals empty_locals dec_clock set_clock];lia.
Qed.
End Price.
