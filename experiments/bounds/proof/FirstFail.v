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
Local Opaque installed enhanced.
Definition firstList := 1073741830.
Section Count.
Context {F:Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Theorem once_count (d:@Detector F) e p :
 correct d -> @Cost F installed p 1 -> @free F p ->
 forall s n, code s=installed -> d e p s=Some n ->
 clock s <= n+1+clock (snd (evaluate (While e p,s))).
Proof.
 intros D C A s n H G.
 set (R := fun u => match d e p u with Some k => k | _ => 0 end).
 assert (K : pays e p (fun u => code u=installed /\ exists k, d e p u=Some k)
   (fun u => R u+1)).
 { apply terminal;[assumption|assumption|intros u [J _];exact J| |].
   - intros u [_ [k J]] T. unfold R. rewrite J. exact (proj1 (D _ _ _ _ T J)).
   - intros u r v [J [k U]] E M T. destruct (proj2 (D _ _ _ _ E U) _ _ M T) as (l&L&Y).
     split;[split;[exact (same_code installed _ _ _ _ M J)|eauto]|]. unfold R. rewrite L,U;exact Y. }
 pose proof (Loops.loop_budget _ _ _ _ K s (conj H (ex_intro _ _ G))) as A'.
 unfold R in A'; rewrite G in A'. exact A'.
Qed.
Lemma few_checks x n p q b :
 n<2^63 -> motion unitUp ix p=Some true -> motion unitUp x p=Some false ->
 @Cost F installed p 1 -> @free F p -> @Cost F installed q b ->
 forall s w, code s=installed -> has x w s -> w2n w<=n -> has ix (n2w 0) s ->
 clock s<=n+1+b+clock (snd (evaluate (Seq (While (test_x x) p) q,s))).
Proof.
 intros N U D P W Q s w C H L I.
 assert (G : counts (test_x x) p s=Some (w2n w)).
 { unfold counts. unfold test_x,plan,Credits.choose,steps;cbn beta iota. rewrite U.
   cbn [credit];unfold end_index,fixed;cbn beta iota. rewrite D.
   unfold value,has in *. cbn [eval]. rewrite H,I. cbn [ValWord].
   change (Some (ReachGuard.index true w-9223372036854775808)=Some (w2n w)).
   unfold ReachGuard.index. rewrite (proj2 (N.leb_gt _ _)) by (change (2^63) with 9223372036854775808 in N;lia).
   f_equal;lia. }
 pose proof (once_count _ _ _ counting P W s _ C G) as B.
 rewrite evaluate_unfold;cbn [evaluate_body]. rewrite fix_clock_evaluate.
 destruct (evaluate (While _ _,s)) as [[r|] t] eqn:E;cbn [snd] in B.
 - cbn [snd];nia.
 - specialize (Q t (same_code _ _ _ _ _ E C));nia.
Qed.
Theorem list_price : @Cost F installed (routine guestFn_ssz_split_var_list) firstList.
Proof.
 destruct (open_prices _ g2prices) as (_&_&_&_&A&_).
 change firstList with (0+(1+(1+(1+(1+2+(maxList+1+0)))))).
 cbn [routine guestFn_ssz_split_var_list body].
 apply compose;[apply (charge_sound installed _ fail_sound);reflexivity|].
 apply compose;[apply (charge_sound installed _ fail_sound);reflexivity|].
 apply after_read. apply skip_before;[apply (charge_sound installed _ fail_sound);reflexivity|apply preserves_ok;reflexivity|].
 apply quartered. apply skip_before;[apply (charge_sound installed _ fail_sound);reflexivity|apply preserves_ok;reflexivity|].
 eapply hold_call;[discriminate|exact enhanced_sound|exact A|].
 apply initial_x;[discriminate|]. apply prev;[discriminate|discriminate|].
 apply few_checks;[reflexivity|reflexivity|reflexivity| |free_path|];apply (charge_sound installed _ fail_sound);reflexivity.
Qed.
End Count.
