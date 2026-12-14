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
From Candidate Require Import InputCopy.
Definition trapName := strlit "trap_with".
Example trap_code : FLOOKUP installed trapName = binding guestFn_trap_with.
Proof. exact (eq_refl (binding guestFn_trap_with) <: FLOOKUP installed trapName = binding guestFn_trap_with). Qed.
Local Opaque installed enhanced.
Section NoReturn.
Context {F : Type}.
Definition no_value (p:prog 64) :=
 forall (s:state 64 F) v u, evaluate (p,s) <> (Some (panSem.Return v),u).
Lemma chain p q : no_value p -> no_value q -> no_value (Seq p q).
Proof.
 intros A B s v u H. rewrite evaluate_unfold in H;cbn [evaluate_body] in H.
 rewrite fix_clock_evaluate in H. destruct (evaluate (p,s)) as [[r|] t] eqn:E.
 - injection H as H U;subst;exact (A _ _ _ E).
 - exact (B _ _ _ H).
Qed.
Ltac cannot_return :=
 intros s v u H; rewrite evaluate_unfold in H;cbn [evaluate_body] in H;
 try unfold sh_mem_store in H;
 repeat match type of H with context[match ?h with _ => _ end] => destruct h;try discriminate end.
Lemma no_store_value op e z : no_value (ShMemStore op e z).
Proof. cannot_return. Qed.
Lemma no_ext_value f a b c d : no_value (panLang.ExtCall f a b c d).
Proof. cannot_return. Qed.
Lemma no_raise_value i e : no_value (Raise i e).
Proof. cannot_return. Qed.
Lemma trap_no_value : no_value (routine guestFn_trap_with).
Proof.
 cbn [routine guestFn_trap_with body].
 repeat first [apply chain | apply no_store_value | apply no_ext_value | apply no_raise_value].
Qed.
Definition trap : prog 64 := Call (Some (None,None)) trapName [panLang.Const (n2w 8)].
Lemma trap_lookup (args:list (v 64)) p loc ret :
 lookup_code installed trapName args = Some (p,(loc,ret)) -> p=routine guestFn_trap_with.
Proof.
 unfold lookup_code. rewrite trap_code. cbn [binding guestFn_trap_with].
 destruct (_ && _)%bool;[|discriminate]. intro H;injection H as H E R;subst;reflexivity.
Qed.
Lemma trap_stops (s:state 64 F) u : code s = installed -> evaluate (trap,s) <> (None,u).
Proof.
 intros A H. rewrite evaluate_unfold in H;cbn [trap evaluate_body] in H.
 destruct (OPT_MMAP _ _) as [args|];[|discriminate].
 rewrite A in H. destruct (lookup_code _ _ _) as [[p [lc ret]]|] eqn:K;[|discriminate].
 destruct (clock s =? 0);[discriminate|]. rewrite fix_clock_evaluate in H.
 destruct (evaluate (p,_)) as [[[| | | |z| | ]|] t] eqn:E. 5: shelve. all: discriminate H. Unshelve.
 rewrite (trap_lookup _ _ _ _ K) in E. exact (trap_no_value _ _ _ E).
Qed.
Lemma trap_price : @Cost F installed trap 1.
Proof.
 change (@Cost F installed trap (1+0)).
 apply unit_call. intros s vs q lc ret C G L. rewrite (trap_lookup _ _ _ _ L).
 exact (charge_sound installed enhanced enhanced_sound (routine guestFn_trap_with)
   0 eq_refl (set_locals lc (dec_clock s)) C).
Qed.
Definition validate : prog 64 :=
 If (Cmp Lower (panLang.Const (n2w 1073741808)) (Var Local lenName)) trap Skip.
Lemma gate q n :
 @Under F lenName 1073741808 installed q n -> 1 <= n ->
 @Cost F installed (Seq validate q) n.
Proof.
 intros A P s C. rewrite evaluate_unfold;cbn [evaluate_body].
 rewrite fix_clock_evaluate. rewrite evaluate_unfold. cbn [validate evaluate_body eval ValWord].
 destruct (FLOOKUP (locals s) lenName) as [[[w]| | ]|] eqn:V;try (cbn [snd];lia).
 cbn [word_cmp ValWord]. rewrite word_lo_w2n. change (w2n (n2w 1073741808:word 64)) with 1073741808.
 destruct (1073741808 <? w2n w) eqn:G.
 - pose proof (trap_price s C) as B. cbn [ValWord].
   change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true. cbn beta iota.
   destruct (evaluate (trap,s)) as [[r|] u] eqn:H;[cbn [snd] in *;lia|].
   exfalso;exact (trap_stops _ _ C H).
 - apply N.ltb_ge in G. cbn [ValWord]. change (negb (bool_decide ((n2w 0:word 64)=n2w 0))) with false. cbn beta iota. rewrite evaluate_unfold. cbn [evaluate_body].
   apply A;[assumption|unfold number;rewrite V;exact G].
Qed.
End NoReturn.
