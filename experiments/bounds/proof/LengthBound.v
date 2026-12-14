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
Definition rName := strlit "r".
Definition fieldGuard := Cmp Less (Var Local ix) (RField 1 (Var Local rName)) : exp 64.
Definition byteBody :=
 match routine guestFn_decode_bytes_list with
 | DecCall _ _ _ _ (Dec _ _ _ (Seq (While _ p) _)) => p | _ => Skip end.
Local Opaque installed.
Section ByteCheck.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Definition record_bound s a w := FLOOKUP (locals s) rName =
 Some (panSem.RStruct [a;ValWord w]).
Definition context (a:v 64) w s :=
 code s=installed /\ record_bound s a w /\ number ix s<2^63.
Lemma frame_ok : @keeps F rName byteBody.
Proof. apply preserves_ok;reflexivity. Qed.
Lemma body_ok : @Cost F installed byteBody 1.
Proof. apply (charge_sound installed _ fail_sound);reflexivity. Qed.
Lemma counter_ok : @effect F unitUp ix byteBody true.
Proof. apply sound;reflexivity. Qed.
Lemma condition a w s : context a w s -> w2n w<=maxList ->
 enabled fieldGuard s -> exists z, has ix z s /\ number ix s=w2n z /\ number ix s<w2n w.
Proof.
 intros (_&A&B) W E.
 destruct (ReachGuard.test true _ _ _ E) as (z&y&Z&Y&L).
 unfold record_bound in A. cbn [eval] in Y. rewrite A in Y.
 change (Some (ValWord w)=Some (ValWord y)) in Y. injection Y as Y;subst y.
 change (has ix z s) in Z. unfold has in Z. unfold number in *;rewrite Z in *.
 exists z. split;[exact Z|]. split;[reflexivity|]. cbn [ValWord] in B |- *.
 unfold ReachGuard.index in L. unfold maxList in W. change (2^63) with 9223372036854775808 in B.
 rewrite (proj2 (N.leb_gt _ _) B),(proj2 (N.leb_gt _ _)) in L by lia. lia.
Qed.
Lemma byte_loop a w : w2n w<=maxList ->
 pays fieldGuard byteBody (context a w) (fun s=>(w2n w-number ix s)*(1+1)).
Proof.
 intro W. apply (ranked installed);[exact body_ok|intros s H;exact (proj1 H)| |].
 - intros s I E. destruct (condition _ _ _ I W E) as (z&_&_&L);lia.
 - intros s r u I G T K. destruct (condition _ _ _ I W G) as (z&Z&D&L).
   destruct I as (H&A&B). pose proof (frame_ok _ _ _ T K) as J.
   assert (R : Motion.returns r) by (destruct r as [[]|];try contradiction;constructor).
   pose proof (proj2 (counter_ok z (dec_clock s) r u Z T R)) as U.
   assert (P : number ix u=number ix s+1).
   { unfold number at 1. unfold has in U. rewrite U.
     change (w2n (word_add z (n2w 1))=number ix s+1).
     rewrite after_add;change (w2n (n2w 1:word 64)) with 1;unfold last;lia. }
   split;[split;[exact (same_code _ _ _ _ _ T H)|split]|].
   + unfold record_bound. unfold same in J. rewrite J. exact A.
   + unfold maxList in W;lia.
   + lia.
Qed.
Lemma byte_tail s a w : code s=installed -> record_bound s a w -> w2n w<=maxList ->
 clock s<=maxList*2+clock (snd (evaluate (Dec ix One (panLang.Const (n2w 0))
   (Seq (While fieldGuard byteBody) (panLang.Return (Var Local rName))),s))).
Proof.
 intros H A W. rewrite evaluate_unfold;cbn [evaluate_body eval].
 destruct (bool_decide _);[|cbn [snd];lia].
 match goal with |- context[evaluate (Seq _ _,?u)] => set (z:=u) end.
 assert (Init : context a w z) by (split;[exact H|split;[exact A|reflexivity]]).
 pose proof (Loops.loop_budget _ _ _ _ (byte_loop a w W) _ Init) as L.
 rewrite evaluate_unfold;cbn [evaluate_body];rewrite fix_clock_evaluate.
 destruct (evaluate (While _ _,z)) as [[r|] t] eqn:E.
 - cbn [snd clock set_locals] in *. change (clock z) with (clock s) in L;lia.
 - pose proof (zero_cost installed (panLang.Return (Var Local rName)) I t (same_code _ _ _ _ _ E H)) as D.
   destruct (evaluate (panLang.Return _,_)).
   cbn [snd clock set_locals] in *. change (clock z) with (clock s) in L;lia.
Qed.
End ByteCheck.
