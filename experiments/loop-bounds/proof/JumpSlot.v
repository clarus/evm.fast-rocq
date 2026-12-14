From Galette Require Import Base Classical.
From Galette.HOL.src.n_bit Require Import words alignment.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From InitE.Guest Require Import Ast HostMemory GasLimit.
From InitE.InitE Require Import SourceSemantics Observations.
From Candidate Require Import Source Guest CertificateTable Events Body Guard Witness Scalar Counter Frame Caps.
From Candidate Require Import Loops Motion MotionProof ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import Tight.
Open Scope hol_string_scope.
Open Scope N_scope.
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas ExpChecked Quartet.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).
Import FrameCongruence.
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall Grade GradeTable.
Implicit Types (l:Level) (k n:N).
Import ChargeGas.
Implicit Types (Q:World->list Pair->Prop).
Import CoreWrites.
Import FrameLocal.

Definition dest := strlit "dest".
Definition valid := strlit "is_valid_jumpdest".
Definition test := strlit "ok".
Definition jump := strlit "op_jump".
Definition jumpi := strlit "op_jumpi".
Definition cond := strlit "cond".
Definition zero := strlit "z".
Definition code :=
 DecCall test One valid [ref dest]
   (Seq (If (eq0 (ref test)) (Raise exception (lit 6)) Skip)
    (Seq (put ev 0 (RField 0 (ref dest))) (panLang.Return (lit 0)))).
Definition skip_command :=
 If (nz (ref zero)) (Seq (issue pc_add [lit 1]) (panLang.Return (lit 0))) Skip.
Definition plain := DecCall dest ExpChecked.shape4 stack_pop []
 (Seq (issue charge [lit 8]) code).
Definition branch := DecCall dest ExpChecked.shape4 stack_pop []
 (DecCall cond ExpChecked.shape4 stack_pop []
 (Seq (issue charge [lit 10])
 (DecCall zero One (strlit "u256_is_zero") [ref cond] (Seq skip_command code)))).
Lemma plain_code : FLOOKUP installed jump=Witness.binding guestFn_op_jump.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_op_jump)). Qed.
Lemma branch_code : FLOOKUP installed jumpi=Witness.binding guestFn_op_jumpi.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_op_jumpi)). Qed.
Definition loaded s := exists x,gives s (RField 0 (ref dest)) x.
Lemma next_value s u v : shape_of v=ExpChecked.shape4 -> loaded (Meter.later s dest v u).
Proof.
 intros H. destruct (Quartet.quad _ H) as (a&b&c&d&->).
 exists a. unfold gives. cbn [Meter.later set_var set_locals eval ref locals].
 rewrite FLOOKUP_UPDATE. destruct (decide _);[reflexivity|congruence].
Qed.
Lemma preserve s u v j : j<>dest->loaded s->loaded (Meter.later s j v u).
Proof.
 intros H [x X]. exists x. unfold gives in *.
 cbn [Meter.later set_var set_locals eval ref locals] in *. rewrite FLOOKUP_UPDATE.
 destruct (decide _);[congruence|exact X].
Qed.
Definition progress J p l := forall s k r t,proper s->has_level J l k (image s)->loaded s->
 run p s r t->post J Charged Closed k r (image t).
Lemma pop J p : specification J stack_pop Open ->progress J p Open ->
 ensures J Charged (DecCall dest ExpChecked.shape4 stack_pop [] p) Open Closed.
Proof.
 intros H K s k r t P I E. destruct (binding_run _ _ _ _ _ _ _ _ P E)
   as (u&z&(vs&V0&F)&Y).
 pose proof (Grade.call J Open Open Open _ _ _ _ _ _ (H _) eq_refl P I F) as N.
 destruct Y as [(v&h&->&G&T&->)|(Z&->&->)].
 - exact (K (Meter.later s dest v u) k _ _ (from_end _ _ _ _ _ P F) N (next_value _ _ _ G) T).
 - destruct z as [[]|];try contradiction;exact N.
Qed.
Lemma bind J j sh name args q l :
 j<>dest->specification J name Open->progress J q l->(l=Open \/ l=Charged)->
 progress J (DecCall j sh name args q) l.
Proof.
 intros D M H T s k r t P I X E.
 destruct (binding_run _ _ _ _ _ _ _ _ P E) as (u&z&(vs&V0&F)&Y).
 assert (B:onward_level l Open=Some l) by (destruct T as [-> | ->];reflexivity).
 pose proof (Grade.call J l Open l _ _ _ _ _ _ (M _) B P I F) as N.
 destruct Y as [(v&h&->&G&A&->)|(Z&->&->)].
 - exact (H (Meter.later s j v u) k _ _ (from_end _ _ _ _ _ P F) N (preserve _ _ _ _ D X) A).
 - destruct z as [[]|];try contradiction;exact N.
Qed.
Lemma debit J n q : GradeTable.checks J->cost (W n)=Charged->progress J q Charged->
 progress J (Seq (issue charge [lit n]) q) Open.
Proof.
 intros C U H s k r t P I X E. destruct (Unpack.separate _ _ _ _ _ E) as [[D A]|(u&A&B)].
 - pose proof (GradeInvoke.direct J Charged charge [lit n] (Some None) Open Charged Charged Charged
   ltac:(intros s1 vs F;injection F as <-;specialize (C (W n));rewrite U in C;exact C)
   eq_refl eq_refl eq_refl s k r t P I A) as T. destruct r;[exact T|contradiction].
 - destruct (FrameCall.regular _ _ _ _ P A) as (vs&v&L&[y G]&->). injection L as <-.
   specialize (C (W n)). rewrite U in C.
   pose proof (Grade.call J Open Charged Charged _ _ _ _ _ _ C eq_refl P I G) as N.
   exact (H _ k _ _ (outcome_ok _ _ _ _ P A) N X B).
Qed.
