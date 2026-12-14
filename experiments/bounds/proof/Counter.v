(** Machine-word countdown without a mathematical-integer assumption. *)
From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Source Guest Loops Frame.
Open Scope N_scope.
Definition testing x : exp 64 := Cmp Lower (panLang.Const (n2w 0)) (Var Local x).
Definition subtract x : prog 64 :=
 Assign Local x (Op Sub [Var Local x; panLang.Const (n2w 1)]).
Section Decrease.
Context {F : Type}.
Definition number x (s : state 64 F) :=
 match FLOOKUP (locals s) x with Some (Val (Word w)) => w2n w | _ => 0 end.
Lemma positive x (s : state 64 F) : enabled (testing x) s ->
 exists w, FLOOKUP (locals s) x = Some (Val (Word w)) /\ 0 < w2n w.
Proof.
 intros (v&E&T&_). cbn [testing eval ValWord] in E.
 destruct (FLOOKUP _ _) as [[[w]| | ]|] eqn:A; try discriminate.
 exists w; split; [reflexivity|].
 change (Some (ValWord (if word_lo (n2w 0) w then n2w 1 else n2w 0)) = Some (Val (Word v))) in E.
 rewrite word_lo_w2n in E. change (w2n (n2w 0 : word 64)) with 0 in E.
 destruct (0 <? w2n w) eqn:G; [apply N.ltb_lt;exact G|].
 injection E as E; subst v; discriminate.
Qed.
Lemma decreases x p (s : state 64 F) r u :
 preserves x p = true -> enabled (testing x) s ->
 evaluate (Seq (subtract x) p,dec_clock s) = (r,u) -> stays r ->
 number x u < number x s.
Proof.
 intros P H E K. destruct (positive _ _ H) as (w&G&B).
 rewrite evaluate_unfold in E; cbn [evaluate_body] in E. rewrite fix_clock_evaluate in E.
 assert (D : eval (dec_clock s) (Op Sub [Var Local x; panLang.Const (n2w 1)]) =
   Some (ValWord (word_sub w (n2w 1)))).
 { cbn [eval OPT_MMAP locals dec_clock set_clock]; rewrite G; reflexivity. }
 rewrite evaluate_unfold in E; cbn [subtract evaluate_body] in E.
 rewrite D in E. destruct (is_valid_value _ _ _ _) eqn:OK; [|injection E as E1 E2; subst; contradiction].
 change (evaluate (p,set_var x (ValWord (word_sub w (n2w 1))) (dec_clock s)) = (r,u)) in E.
 pose proof (@preserves_ok F x p P _ _ _ E K) as U. unfold same in U.
 change (FLOOKUP (locals u) x = FLOOKUP (FUPDATE (locals s)
    (x,ValWord (word_sub w (n2w 1)))) x) in U.
 rewrite FLOOKUP_UPDATE in U. destruct (decide (x=x)); [|contradiction].
 unfold number. rewrite U,G. cbn [ValWord]. rewrite word_sub_w2n.
 - change (w2n (n2w 1 : word 64)) with 1. lia.
 - rewrite word_ls_w2n. apply N.leb_le. change (w2n (n2w 1 : word 64)) with 1. lia.
Qed.
Theorem countdown x p env b :
 preserves x p = true -> @Cost F env (Seq (subtract x) p) b ->
 forall s, code s = env ->
 clock s <= number x s * (1+b) +
   clock (snd (evaluate (While (testing x) (Seq (subtract x) p),s))).
Proof.
 intros A B. apply (loop_budget (testing x) (Seq (subtract x) p)
 (fun s => code s = env) (fun s => number x s * (1+b))).
 apply (ranked env); [exact B|auto| |].
 - intros s _ H. destruct (positive _ _ H) as (w&G&L). unfold number. rewrite G. exact L.
 - intros s r u C H E K. split.
   + exact (same_code env _ _ _ _ E C).
   + exact (decreases x p s r u A H E K).
Qed.
End Decrease.
Print Assumptions countdown.
