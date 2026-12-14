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
Local Opaque installed.
Definition fewerTicks := 2147483655.
Section Loop.
Context {F:Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Lemma byte_once a w : w2n w<=maxList ->
 pays fieldGuard byteBody (context a w) (fun s=>(w2n w-number ix s)+1).
Proof.
 intro W. apply terminal;[exact body_ok|unfold byteBody;cbn [routine guestFn_decode_bytes_list body];free_path|intros s H;exact (proj1 H)| |].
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
Lemma tail_once s a w : code s=installed -> record_bound s a w -> w2n w<=maxList ->
 clock s<=maxList+1+clock (snd (evaluate (Dec ix One (panLang.Const (n2w 0))
   (Seq (While fieldGuard byteBody) (panLang.Return (Var Local rName))),s))).
Proof.
 intros H A W. rewrite evaluate_unfold;cbn [evaluate_body eval].
 destruct (bool_decide _);[|cbn [snd];lia].
 match goal with |- context[evaluate (Seq _ _,?u)] => set (z:=u) end.
 assert (Init : context a w z) by (split;[exact H|split;[exact A|reflexivity]]).
 pose proof (Loops.loop_budget _ _ _ _ (byte_once a w W) _ Init) as L.
 rewrite evaluate_unfold;cbn [evaluate_body];rewrite fix_clock_evaluate.
 destruct (evaluate (While _ _,z)) as [[r|] t] eqn:E.
 - cbn [snd clock set_locals] in *. change (clock z) with (clock s) in L;lia.
 - pose proof (zero_cost installed (panLang.Return (Var Local rName)) I t (same_code _ _ _ _ _ E H)) as D.
   destruct (evaluate (panLang.Return _,_)).
   cbn [snd clock set_locals] in *. change (clock z) with (clock s) in L;lia.
Qed.
Theorem tighter : @Cost F installed (routine guestFn_decode_bytes_list) fewerTicks.
Proof.
 change fewerTicks with (1+firstList+(maxList+1)). cbn [routine guestFn_decode_bytes_list body].
 eapply through_result;[exact list_code|exact list_price|exact bounded_output|].
 intros s v C (a&w&->&L) H. exact (tail_once s a w C H L).
Qed.
End Loop.
