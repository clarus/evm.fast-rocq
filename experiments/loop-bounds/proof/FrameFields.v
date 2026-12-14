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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).

Record World := world {
 reg: fmap varname (v 64);
 mem: word 64->word_lab 64
}.
Definition image s := world (globals s) (memory s).
Implicit Types (m n:World).
Definition ptr m f a := FLOOKUP (reg m) f=Some (V a).
Definition cell m f k w := exists a,ptr m f a /\ mem m (plus a k)=Word w.
Definition ready m := cell m cc 32 (W 0) /\ exists w,cell m ev 104 w /\ w<>W 0.
Definition subframe m := exists w,cell m cc 16 w /\ w<>W 0.
Definition active m := if classical_dec (ready m) then 1 else 0.
Lemma active_le m : active m<=1.
Proof. unfold active. destruct (classical_dec _);lia. Qed.
Lemma awake m : ready m->active m=1.
Proof. unfold active. destruct (classical_dec _);tauto. Qed.
Lemma cell_read s f k w : gives s (field f k) w -> cell (image s) f k w.
Proof.
 intros A. destruct (Access.load _ _ _ A) as (a&B&_&C).
 apply sum_eval in B as (x&y&H&Y&J). cbn [eval] in Y.
 injection Y as Y. subst a y. exists x. split;[exact H|].
 injection C as C. symmetry. exact C.
Qed.
Lemma unique m f k w x : cell m f k w -> cell m f k x -> w=x.
Proof. intros (a&A&B) (b&C&D). unfold ptr in *. rewrite A in C;injection C as C;subst b.
 rewrite B in D. now injection D. Qed.
Lemma sleep m : cell m cc 32 (W 1)->active m=0.
Proof.
 intros A. unfold active. destruct (classical_dec _) as [[B _]|];[|reflexivity].
 pose proof (unique _ _ _ _ _ A B) as E. discriminate E.
Qed.
Lemma fork s e p q r t : run (If e p q) s r t ->
 exists w,eval s e=Some (V w) /\
  (if negb (bool_decide (w=n2w 0)) then run p s r t else run q s r t).
Proof.
 intros [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:W;try reject E.
 exists w;split;[reflexivity|]. destruct (negb _);split;assumption.
Qed.
Lemma compared s cmp e arg p q r t : run (If (Cmp cmp e arg) p q) s r t ->
 exists w v, gives s e w /\ gives s arg v /\
  (if word_cmp cmp w v then run p s r t else run q s r t).
Proof.
 intros A. destruct (fork _ _ _ _ _ _ A) as (w&E&_). cbn [eval] in E.
 destruct (eval s e) as [[[x]| | ]|] eqn:X,(eval s arg) as [[[y]| | ]|] eqn:Y;try discriminate E.
 exists x,y;split;[exact X|split;[exact Y|]].
 exact (Unpack.choice _ _ _ _ _ _ _ (WordData.compare s cmp _ _ _ _ X Y) A).
Qed.
Lemma equal_case s e p q r t : run (If (eq0 e) p q) s r t ->
 (gives s e (W 0) /\ run p s r t) \/ (exists w,gives s e w /\ w<>W 0 /\ run q s r t).
Proof.
 intros A. destruct (compared _ _ _ _ _ _ _ _ A) as (w&z&H&K&Y).
 unfold gives in K. cbn [eval lit] in K. injection K as K;subst z.
 change (if bool_decide (w=W 0) then run p s r t else run q s r t) in Y.
 destruct (bool_decide _) eqn:B.
 - apply bool_decide_spec in B. subst;auto.
 - right. exists w;split;[exact H|split;[|exact Y]].
   intro E;subst w. discriminate B.
Qed.

Lemma nonzero_case s e p q r t : run (If (nz e) p q) s r t ->
 (gives s e (W 0) /\ run q s r t) \/ (exists w,gives s e w /\ w<>W 0 /\ run p s r t).
Proof.
 intros A. destruct (compared _ _ _ _ _ _ _ _ A) as (w&z&H&K&Y).
 unfold gives in K. cbn [eval lit] in K. injection K as K;subst z.
 change (if negb (bool_decide (w=W 0)) then run p s r t else run q s r t) in Y.
 destruct (bool_decide _) eqn:B.
 - apply bool_decide_spec in B. subst;auto.
 - right. exists w;split;[exact H|split;[|exact Y]].
   intro E;subst w. discriminate B.
Qed.
Lemma zero_test s k p q r t : has k (W 0) s ->
 run (If (nz (ref k)) p q) s r t -> run q s r t.
Proof. intros H;exact (Unpack.choice _ _ _ _ _ _ _ (cmpnz _ _ _ (var _ _ _ H) ltac:(lia))). Qed.
Lemma one_test s k p q r t : has k (W 1) s ->
 run (If (nz (ref k)) p q) s r t -> run p s r t.
Proof. intros H;exact (Unpack.choice _ _ _ _ _ _ _ (cmpnz _ _ _ (var _ _ _ H) ltac:(lia))). Qed.
Lemma save s t k j w : k<>j -> has k w t -> has k w (restore j s t).
Proof.
 intros H. unfold has. cbn [restore set_locals locals].
 rewrite FLOOKUP_pan_res_var_thm. destruct (decide _);congruence.
Qed.
Lemma other s j k v w : k<>j -> has k w s -> has k w (set_var j v s).
Proof.
 intros H. unfold has. cbn [set_var set_locals locals].
 rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
