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
From Candidate Require Import DynCost GenericCall MainCost OffsetCall FixedTest.
Definition extended_call (t:Table) f xs :=
 match offsets_bill f xs with Some n => Some n | None => enhanced_call t f xs end.
Fixpoint literalCost (t:Table) (p:prog 64) : option N :=
 match p with
 | Dec _ _ _ a => literalCost t a
 | Seq a b => joinCost N.add (literalCost t a) (literalCost t b)
 | If _ a b => joinCost N.max (literalCost t a) (literalCost t b)
 | While e q => loop_rate e q (literalCost t q)
 | Call (Some (_,Some _)) _ _ => None
 | Call (Some (None,None)) f xs => extended_call t f xs
 | Call _ f _ => enter (t f)
 | DecCall _ _ f _ a => joinCost N.add (enter (t f)) (literalCost t a)
 | Tick => Some 1
 | _ => Some 0 end.
Local Opaque installed.
Section Price.
Context {F : Type}.
Lemma extended_price t f xs b : @Sound F installed t -> extended_call t f xs=Some b ->
 @Cost F installed (Call (Some (None,None)) f xs) b.
Proof.
 intros S. unfold extended_call. destruct (offsets_bill _ _) as [n|] eqn:C.
 - intro H;injection H as H;subst;apply known_offsets;assumption.
 - exact (enhanced_price _ _ _ _ S).
Qed.
Theorem literalCost_sound t : @Sound F installed t ->
 forall p b, literalCost t p=Some b -> @Cost F installed p b.
Proof.
 intro S. induction p as [|x sh e q IH| | | | | |u IHu w IHw|e u IHu w IHw|e q IH| | |
 k f xs|x sh f xs q IH| | | | | | |]; intros b E; cbn [literalCost] in E.
 all: try solve [injection E as E;subst;apply zero_cost;exact I].
 - apply dec_bound;auto.
 - destruct (literalCost t u) as [a|],(literalCost t w) as [c|]; inversion E; subst. apply compose;auto.
 - destruct (literalCost t u) as [a|],(literalCost t w) as [c|]; inversion E; subst. apply Source.choose;auto.
 - exact (loop_cost _ _ _ IH _ E).
 - destruct k as [[[[rk rt]|] [[id [v q]]|]]|];try discriminate E.
   all: first [apply (extended_price t);assumption|apply (no_handler t);[exact S|exact E|exact I]].
 - destruct (t f) as [a|] eqn:G; destruct (literalCost t q) as [c|]; inversion E; subst.
   eapply dec_call_bound; [exact S|exact G|auto].
 - injection E as E;subst;intros s _. rewrite evaluate_unfold;cbn [evaluate_body].
   destruct (clock s =? 0);cbn [snd clock set_locals empty_locals dec_clock set_clock];lia.
Qed.
End Price.
