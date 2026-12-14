(** Finite clock refinement of Galette word_to_stackProof. See wordstack.py. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.rich_list Require Import lastn.
From Galette.HOL.src.list.src.list Require Import extra list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words byte.
From Galette.HOL.src.n_bit.words Require Import lemmas fcp_defs.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist sptree.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.misc.misc Require Import fromList2.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend.reg_alloc Require Import reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend Require Import word_to_stack.
From Galette.cakeml.compiler.backend.semantics Require Import wordConvs.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require Import basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax.
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.


From Galette.cakeml.compiler.backend.semantics.wordProps Require code.
Section Pay.
Context {a : N} {c F : Type}.
Implicit Types (s t u : wordSem.state a c F) (p q : wordLang.prog a).
Definition fee k := if (k=?66)||(k=?90) then 1 else 0.
Definition levy (d:option N) := match d with Some k => fee k | None => 1 end.
Fixpoint bill p : N :=
 match p with
 | wordLang.ShareInst _ _ _ => 1
 | wordLang.Seq x y => bill x + bill y
 | wordLang.If _ _ _ x y => N.max (bill x) (bill y)
 | wordLang.Loop _ x _ | wordLang.MustTerminate x => bill x
 | wordLang.Call r d _ h => levy d + N.max
     (match r with Some (_,(_, (x,_))) => bill x | None => 0 end)
     (match h with Some (_, (x,_)) => bill x | None => 0 end)
 | _ => 0 end.
Fixpoint depth p : N :=
 match p with
 | wordLang.Seq x y | wordLang.If _ _ _ x y => N.max (depth x) (depth y)
 | wordLang.Loop _ x _ => N.max (bill x) (depth x)
 | wordLang.MustTerminate x => depth x
 | wordLang.Call r _ _ h => N.max
     (match r with Some (_,(_, (x,_))) => depth x | None => 0 end)
     (match h with Some (_, (x,_)) => depth x | None => 0 end)
 | _ => 0 end.
Definition allowance m (cd : num_map (N * wordLang.prog a)) :=
 forall k n p, lookup k cd = Some (n,p) -> bill p <= m + fee k /\ depth p <= m.

Definition escaping (r:option (wordSem.result a)) : N :=
 match r with Some (wordSem.Exception _ _) => 1 | _ => 0 end.
Lemma escaping_bound r : escaping r <= 1.
Proof. destruct r as [[]|];reflexivity || (cbn [escaping];lia). Qed.
Lemma free_continue r : wordSem.cont_loop r = true -> escaping r = 0.
Proof. destruct r as [[]|];try discriminate;reflexivity. Qed.
Definition paid p s t r ck :=
 forall m, depth p <= m -> allowance m (wordSem.code t) ->
  ck + (m+1)*wordSem.clock t <= bill p + escaping r + (m+1)*wordSem.clock s.
Lemma code_pay p s t r m :
 wordSem.evaluate (p,s) = (r,t) -> allowance m (wordSem.code t) -> allowance m (wordSem.code s).
Proof.
 intros E H k n q K. eapply H. eapply (proj1 (subspt_lookup _ _) (code.evaluate_code_only_grows _ _ _ _ E)). exact K.
Qed.
Lemma no_more p s t r ck : wordSem.clock t <= wordSem.clock s -> ck <= bill p + escaping r -> paid p s t r ck.
Proof. intros H G m _ _. apply N.add_le_mono;[exact G|apply N.mul_le_mono_l,H]. Qed.
Lemma paid_larger p q s t r ck :
 bill p <= bill q /\ depth p <= depth q -> paid p s t r ck -> paid q s t r ck.
Proof. intros [A D] B m W H. specialize (B m ltac:(lia) H). lia. Qed.
Lemma paid_later p q s t u r ck :
 wordSem.evaluate (q,t) = (r,u) -> paid p s t None ck -> paid p s u r ck.
Proof.
 intros E H m W G. specialize (H m W (code_pay _ _ _ _ _ E G)).
 pose proof (N.mul_le_mono_l _ _ (m+1) (proj1 (wordSem.evaluate_clock _ _ _ _ E))). cbn [escaping] in H. lia.
Qed.
Lemma paid_seq p q s t u r ck j :
 wordSem.evaluate (q,t) = (r,u) -> paid p s t None ck -> paid q t u r j ->
 paid (wordLang.Seq p q) s u r (ck+j).
Proof.
 intros E A B m W G. cbn [bill depth] in W |- *.
 specialize (A m ltac:(lia) (code_pay _ _ _ _ _ E G)). specialize (B m ltac:(lia) G). cbn [escaping] in A. lia.
Qed.
Lemma transfer p s t u r ck : wordSem.clock s = wordSem.clock t ->
 paid p s u r ck -> paid p t u r ck.
Proof. intros D A m W G. rewrite <- D. apply A;auto. Qed.
Lemma paid_end p s t u r ck : wordSem.clock t = wordSem.clock u ->
 wordSem.code t = wordSem.code u -> paid p s t r ck -> paid p s u r ck.
Proof. intros D C A m W G. rewrite <- D. apply A;[auto|rewrite C;exact G]. Qed.
Lemma paid_loop names body en s t u r (q:option (wordSem.result a)) ck j : let p:=wordLang.Loop names body en in wordSem.clock t <> 0 ->
 wordSem.evaluate (p,wordSem.dec_clock t) = (r,u) ->
 wordSem.cont_loop q = true -> paid p s t q ck -> paid p (wordSem.dec_clock t) u r j -> paid p s u r (ck+j).
Proof.
 cbv zeta. intros H E K A B m W G. specialize (B m W G).
 specialize (A m W (code_pay _ _ _ _ _ E G)). cbn [wordSem.clock wordSem.dec_clock wordSem.set_clock] in B.
 replace (wordSem.clock t) with (wordSem.clock t - 1 + 1) in A by lia.
 rewrite N.mul_add_distr_l,N.mul_1_r,(free_continue _ K) in A. cbn [depth bill] in W,A,B |- *. lia.
Qed.

Lemma exit_payment p s t (q:option (wordSem.result a)) ck : paid p s t q ck -> paid p s t (wordSem.exit_loop q) ck.
Proof. intros A m W G. specialize (A m W G). destruct q as [[]|]; exact A. Qed.
Lemma waive_payment p s t (q:option (wordSem.result a)) r ck : escaping q = 0 -> paid p s t q ck -> paid p s t r ck.
Proof. intros H A m W G. specialize (A m W G). rewrite H in A. lia. Qed.
End Pay.
(** Galette-only: the result part of HOL's [goal]. *)
Abbreviation comp_res ac k f f' s res s1 t1 res1 lens :=
  (if ⌜OPTION_MAP compile_result res <> res1⌝ then
     res1 = SOME (Halt (Word (n2w 2))) /\
     isPREFIX (io_events (ffi t1)) (io_events (wordSem.ffi s1)) /\
     the (wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1
   else
     match res with
     | NONE => state_rel ac k f f' s1 t1 lens 0
     | SOME (wordSem.Result _ ys) =>
         state_rel ac k 0 0 s1 t1 lens (LENGTH ys - (k - 1)) /\
         (forall i, i < LENGTH ys ->
           if i + 1 <? k then FLOOKUP (regs t1) (i + 1) = SOME (EL i ys)
           else oEL (LENGTH ys - (i + 1)) (DROP (stack_space t1) (stackSem.stack t1)) = SOME (EL i ys))
     | SOME (wordSem.Exception _ y) =>
         exists l0 l,
           state_rel ac k 0 0 (push_locals l0 l s1) t1 (LASTN (wordSem.handler s + 1) lens) 0 /\
           wordSem.locals s1 = union (fromAList l) (fromAList l0) /\
           FLOOKUP (regs t1) 1 = SOME y
     | SOME (wordSem.Break _) => state_rel ac k f f' s1 t1 lens 0
     | SOME (wordSem.Continue _) => state_rel ac k f f' s1 t1 lens 0
     | SOME _ => wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1
     end).

Section Goal.
Context {a : N} {c ffi_t : Type}.

(** HOL's [goal] (an ML binding): the statement proved by induction. *)
Definition comp_goal (ac : asm_config a) (x : wordLang.prog a * wordSem.state a (N * c) ffi_t) : Prop :=
  let '(prog0, s) := x in
  forall k f f' res s1 (t : stackSem.state a c ffi_t) bs n bs' n' sprog lens,
    wordSem.evaluate (prog0, s) = (res, s1) /\ res <> SOME wordSem.Error /\
    state_rel ac k f f' s t lens 0 /\
    post_alloc_conventions k prog0 /\
    flat_exp_conventions prog0 /\
    comp ac false prog0 (bs, n) (k, (f, f')) = (sprog, (bs', n')) /\
    LENGTH (append bs) <= n /\ n - LENGTH (append bs) <= LENGTH (bitmaps t) /\
    isPREFIX (append bs') (DROP (n - LENGTH (append bs)) (bitmaps t)) /\
    get_labels sprog SUBSET loc_check (code t) /\
    wordLang.max_var prog0 < 2 * f' + 2 * k ->
    exists ck, paid prog0 s s1 res ck /\ exists (t1 : stackSem.state a c ffi_t) res1,
      evaluate (sprog, set_clock (clock t + ck) t) = (res1, t1) /\
      comp_res ac k f f' s res s1 t1 res1 lens.

End Goal.

(** Galette-only: the result part of [comp_goal] when the stackLang result is
    [OPTION_MAP compile_result res]. *)
Lemma bd_neq_false {A} (x : A) : ⌜x <> x⌝ = false.
Proof. apply bd_false'. intros C; apply C; reflexivity. Qed.

Lemma set_clock_add0 {a c ffi_t} (t : stackSem.state a c ffi_t) : set_clock (clock t + 0) t = t.
Proof. rewrite N.add_0_r. apply state_with_const. Qed.

Lemma ev_tick {a c ffi_t} (X : stackSem.state a c ffi_t) :
  evaluate (Tick, X) = if (clock X =? 0)%N then (SOME TimeOut, empty_env X) else (NONE, dec_clock X).
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma ev_break {a c ffi_t} n (X : stackSem.state a c ffi_t) : evaluate (stackLang.Break n, X) = (SOME (Break n), X).
Proof. rewrite evaluate_eqn; reflexivity. Qed.

Lemma ev_continue {a c ffi_t} n (X : stackSem.state a c ffi_t) : evaluate (stackLang.Continue n, X) = (SOME (Continue n), X).
Proof. rewrite evaluate_eqn; reflexivity. Qed.

(** Galette-only: introduce the hypotheses of [comp_goal]. *)
Ltac goal_intro :=
  let k := fresh "k" in let f := fresh "f" in let f' := fresh "f'" in
  let res := fresh "res" in let s1 := fresh "s1" in let t := fresh "t" in
  let bs := fresh "bs" in let n := fresh "n" in let bs' := fresh "bs'" in let n' := fresh "n'" in
  let sprog := fresh "sprog" in let lens := fresh "lens" in
  intros k f f' res s1 t bs n bs' n' sprog lens
    (Hev & Hres & H & Hpac & Hflat & Hcomp & Hbs1 & Hbs2 & Hpre & Hlab & Hmax); pose proof (proj1 (wordSem.evaluate_clock _ _ _ _ Hev)) as BillClock.

Ltac wev H := rewrite wordSem.evaluate_eqn in H; cbn [wordSem.evaluate_body] in H.

