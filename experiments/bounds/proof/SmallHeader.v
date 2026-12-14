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
From Candidate Require Import MotionProof BufferCost DynCost InferPrice PhaseTable ParseCost.
From Candidate Require Import LogicShell KeccakInit.
From Candidate Require Import MainCost PrefixCost ParseBreak.
From Candidate Require Import BeforeMain GenericCall.
From Candidate Require Import OffsetCheck InputGuard.
From Candidate Require Import OffsetCall FixedPass FixedTable.
From Galette.cakeml.semantics Require Import ast.
Import panLang.
From Candidate Require Import FlowCheck ReadLength.
From Candidate Require Import SplitList.
From Candidate Require Import Propagate.
From Candidate Require Import CountReturn.
From Candidate Require Import LengthBound.
From Candidate Require Import DecodeList.
From Candidate Require Import Once.
From Candidate Require Import FirstFail.
From Candidate Require Import ListTotal.
Definition limitName := strlit "lim".
Definition check_limit : prog 64 :=
 If (Cmp Lower (Var Local limitName) (Var Local countName))
  (Call (Some (None,None)) (strlit "ssz_fail") [panLang.Const (n2w 22)]) Skip.
Local Opaque installed enhanced.
Section Header.
Context {F:Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Lemma stops xs s u : code s=installed ->
 evaluate (Call (Some (None,None)) (strlit "ssz_fail") xs,s)<>(None,u).
Proof.
 intros C T. rewrite evaluate_unfold in T;cbn [evaluate_body] in T.
 destruct (OPT_MMAP _ _) as [args|];[|discriminate T].
 rewrite C in T. destruct (lookup_code installed _ _) as [[p [lc ret]]|] eqn:L;[|discriminate T].
 assert (P:p=routine guestFn_ssz_fail) by
   (unfold lookup_code in L;rewrite fail_installed in L;cbn [binding guestFn_ssz_fail] in L;
   destruct (_ && _)%bool in L;[injection L as G Y V;subst;reflexivity|discriminate]).
 subst p. destruct (clock s=?0);[discriminate T|].
 rewrite fix_clock_evaluate in T.
 destruct (evaluate (routine _,_)) as [[[| | | |z| | ]|] t] eqn:E;try discriminate T.
 exact (aborts _ _ _ E).
Qed.
Lemma passed_limit s u w : code s=installed -> has limitName w s ->
 evaluate (check_limit,s)=(None,u) -> below countName (w2n w) u.
Proof.
 intros C A E. rewrite evaluate_unfold in E;cbn [check_limit evaluate_body eval] in E.
 unfold has in A. rewrite A in E. destruct (FLOOKUP (locals s) countName) as [[[z]| | ]|] eqn:G;
 try discriminate E.
 cbn [word_cmp ValWord] in E. rewrite word_lo_w2n in E.
 destruct (w2n w <? w2n z) eqn:B.
 - change (evaluate (Call (Some (None,None)) (strlit "ssz_fail") [panLang.Const (n2w 22)],s)=(None,u)) in E.
   exact (False_rect _ (stops _ _ _ C E)).
 - apply N.ltb_ge in B. change (evaluate (Skip,s)=(None,u)) in E.
   rewrite evaluate_unfold in E;injection E as U;subst. exists z;split;assumption.
Qed.
Lemma carry x y n sh e p b : x<>y -> @holds F x n p b -> @holds F x n (Dec y sh e p) b.
Proof.
 intros D A s w C H W. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (eval s e) as [v|];[|cbn [snd];lia]. destruct (bool_decide _);[|cbn [snd];lia].
 specialize (A (set_var y v s) w C (fresh_scope x y w s v ltac:(congruence) H) W).
 unfold set_var in A |- *. destruct (evaluate (p,_)); exact A.
Qed.
Lemma constrained n p b : @holds F countName n p b ->
 @holds F limitName n (Seq check_limit p) (1+b).
Proof.
 intros A s w C H W. rewrite evaluate_unfold;cbn [evaluate_body];rewrite fix_clock_evaluate.
 pose proof (charge_sound installed _ fail_sound check_limit 1 eq_refl s C) as B.
 destruct (evaluate (check_limit,s)) as [[r|] u] eqn:E;cbn [snd] in B.
 - cbn [snd];lia.
 - destruct (passed_limit _ _ _ C H E) as (z&D&Z).
   specialize (A u z (same_code _ _ _ _ _ E C) D ltac:(lia));lia.
Qed.
Definition split_fees n := 0+(1+(1+(1+(1+2+(n+1+0))))).
Theorem limited_split n : n<2^63 ->
 @holds F limitName n (routine guestFn_ssz_split_var_list) (split_fees n).
Proof.
 intro N. destruct (open_prices _ g2prices) as (_&_&_&_&A&_).
 unfold split_fees. cbn [routine guestFn_ssz_split_var_list body].
 apply skip_before;[apply (charge_sound installed _ fail_sound);reflexivity|apply Frame.choose;[intros s r u E K;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;destruct (eval s _) as [v|];[destruct (_ <=? _)|]; injection E as E B;subst;contradiction|apply preserves_ok;reflexivity]|]. (apply skip_before;[apply (charge_sound installed _ fail_sound);reflexivity|apply preserves_ok;reflexivity|]).
 apply carry;[discriminate|]. apply skip_before;[apply (charge_sound installed _ fail_sound);reflexivity|apply preserves_ok;reflexivity|].
 apply carry;[discriminate|]. apply constrained.
 eapply hold_call;[discriminate|exact enhanced_sound|exact A|].
 apply initial_x;[discriminate|]. apply prev;[discriminate|discriminate|].
 apply few_checks;[assumption|reflexivity|reflexivity| |free_path|];apply (charge_sound installed _ fail_sound);reflexivity.
Qed.
End Header.
