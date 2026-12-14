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
From Candidate Require Import SmallHeader.
Definition resultCap n (z:v 64) :=
 exists a b,z=panSem.RStruct [a;ValWord b] /\ w2n b<=n.
Section Header.
Context {F:Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Definition validLimit n s := code s=installed /\ below limitName n s.
Lemma stay n p q : @no_value F p -> motion unitUp limitName p=Some false ->
 @post F (validLimit n) q (resultCap n) -> @post F (validLimit n) (Seq p q) (resultCap n).
Proof.
 intros A B C. apply step;[exact A| |exact C].
 intros s u (J&w&W&L) E. split;[exact (same_code _ _ _ _ _ E J)|].
 exists w. split;[|assumption]. exact (proj2 (sound _ _ _ _ B w s _ u W E I)).
Qed.
Lemma store n x sh e p : x<>limitName ->
 @post F (validLimit n) p (resultCap n) -> @post F (validLimit n) (Dec x sh e p) (resultCap n).
Proof.
 intros D A. apply (dec_info _ (validLimit n));[|exact A]. intros s v (J&w&W&L) _.
 split;[exact J|]. exists w;split;[apply fresh_scope;assumption|assumption].
Qed.
Lemma reached n q :
 @post F (below countName n) q (resultCap n) ->
 @post F (validLimit n) (Seq check_limit q) (resultCap n).
Proof.
 intros A s v u (C&w&W&L) E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (check_limit,s)) as [[r|] t] eqn:G.
 - injection E as R U;subst. assert (N:@no_value F check_limit) by (unfold check_limit;no_result).
   exfalso;exact (N _ _ _ G).
 - destruct (passed_limit _ _ _ C W G) as (z&H&B). eapply A;[exists z;split;[exact H|lia]|exact E].
Qed.
Lemma if_empty n e p :
 @post F (validLimit n) p (resultCap n) ->
 @post F (validLimit n)
   (Seq (If e (panLang.Return (panLang.RStruct [panLang.Const (n2w 0);panLang.Const (n2w 0)])) Skip) p) (resultCap n).
Proof.
 intros A s v u H E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[z]| | ]|];try discriminate E.
 destruct (negb _);rewrite evaluate_unfold in E;cbn [evaluate_body eval OPT_MMAP option.OPTION_BIND Basics.compose] in E.
 - cbn [option.OPTION_BIND Basics.compose] in E. destruct (_ <=? _) in E;[|discriminate E]. injection E as L U. subst v.
   exists (ValWord (n2w 0)),(n2w 0);split;[reflexivity|apply N.le_0_l].
 - exact (A _ _ _ H E).
Qed.
Lemma finish_under n a : @post F (below countName n)
 (panLang.Return (panLang.RStruct [a; Var Local countName])) (resultCap n).
Proof.
 intros s v u (w&W&L) E. rewrite evaluate_unfold in E;cbn [evaluate_body eval OPT_MMAP option.OPTION_BIND Basics.compose] in E.
 unfold has in W. rewrite W in E. destruct (eval s a) as [z|];[|discriminate E].
 cbn [option.OPTION_BIND Basics.compose] in E. destruct (_ <=? _) in E;[|discriminate E]. injection E as Q J;subst v.
 exists z,w;auto.
Qed.
Theorem header_return n : @post F (validLimit n) (routine guestFn_ssz_split_var_list) (resultCap n).
Proof.
 cbn [routine guestFn_ssz_split_var_list body].
 apply if_empty. apply stay;[no_result|reflexivity|].
 apply store;[discriminate|]. apply stay;[no_result|reflexivity|].
 apply store;[discriminate|]. apply reached.
 apply keep_call;[discriminate|]. apply keep_dec;[discriminate|]. apply keep_dec;[discriminate|].
 apply track;[no_result|reflexivity|]. apply track;[no_result|reflexivity|]. apply finish_under.
Qed.
End Header.
