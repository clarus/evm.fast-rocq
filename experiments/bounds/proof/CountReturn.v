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
Definition pairBound (z:v 64) :=
 exists a b,z=panSem.RStruct [a;ValWord b] /\ w2n b<=maxList.
Section Post.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Lemma empty_case e p :
 @post F (fun _=>True) p pairBound ->
 @post F (fun _=>True)
   (Seq (If e (panLang.Return (panLang.RStruct [panLang.Const (n2w 0);panLang.Const (n2w 0)])) Skip) p) pairBound.
Proof.
 intros A s v u H E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[z]| | ]|];try discriminate E.
 destruct (negb _);rewrite evaluate_unfold in E;cbn [evaluate_body eval OPT_MMAP option.OPTION_BIND Basics.compose] in E.
 - cbn [option.OPTION_BIND Basics.compose] in E. destruct (_ <=? _) in E;[|discriminate E]. injection E as L U. subst v.
   exists (ValWord (n2w 0)),(n2w 0);split;[reflexivity|apply N.le_0_l].
 - exact (A _ _ _ I E).
Qed.
Lemma store_first a b c d p :
 @post F (below firstName 4294967295) p pairBound ->
 @post F (fun _ => True) (Dec firstName One (pack a b c d) p) pairBound.
Proof.
 intro A. apply (dec_info _ (below firstName 4294967295));[|exact A].
 intros s v _ E. destruct (packed _ _ _ _ _ _ E) as (w&->&L).
 exists w. split;[reflexivity|lia].
Qed.
Lemma store_count p :
 @post F (below countName maxList) p pairBound ->
 @post F (below firstName 4294967295) (Dec countName One quarter p) pairBound.
Proof.
 intro A. apply (dec_info _ (below countName maxList));[|exact A].
 intros s v (w&W&L) E. destruct (divide4 _ _ W L) as (z&D&Z).
 rewrite D in E. injection E as E;subst v. exists z;split;[reflexivity|exact Z].
Qed.
Lemma finish a : @post F (below countName maxList)
 (panLang.Return (panLang.RStruct [a; Var Local countName])) pairBound.
Proof.
 intros s v u (w&W&L) E. rewrite evaluate_unfold in E;cbn [evaluate_body eval OPT_MMAP option.OPTION_BIND Basics.compose] in E.
 unfold has in W. rewrite W in E. destruct (eval s a) as [z|];[|discriminate E].
 cbn [option.OPTION_BIND Basics.compose] in E. destruct (_ <=? _) in E;[|discriminate E]. injection E as Q J;subst v.
 exists z,w;auto.
Qed.
Theorem bounded_output : @post F (fun _=>True) (routine guestFn_ssz_split_var_list) pairBound.
Proof.
 cbn [routine guestFn_ssz_split_var_list body].
 apply empty_case. apply step;[no_result|auto|].
 apply store_first. apply track;[no_result|reflexivity|].
 apply store_count. apply track;[no_result|reflexivity|].
 apply keep_call;[discriminate|]. apply keep_dec;[discriminate|]. apply keep_dec;[discriminate|].
 apply track;[no_result|reflexivity|]. apply track;[no_result|reflexivity|]. apply finish.
Qed.
End Post.
