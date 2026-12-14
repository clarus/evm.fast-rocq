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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Triple.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating.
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
Implicit Types (Q:World->list Pair->Prop) (i j:N) (e:exp 64) (key:varname).
Import Saturating.

Definition amount := strlit "amount".
Definition gl := strlit "gl".
Definition sg := strlit "sgl".
Definition tot := strlit "tot".
Definition rem := strlit "rem".
Definition spill := strlit "spilled".
Definition from_gl := strlit "from_gl".
Definition take := strlit "charge_state_gas".
Definition give := strlit "credit_state_gas_refund".
Definition success := panLang.Return (lit 0).
Definition ok := Some (panSem.Return (V (W 0))).
Definition conditional key p q := Seq (If (Cmp NotLower (ref key) (ref amount)) p Skip) q.
Definition pay := Seq (FrameStore.put ev 72 (Op Sub [ref sg;ref amount])) success.
Definition use := Dec rem One (Op Sub [ref amount;ref sg])
 (Seq (FrameStore.put ev 72 (lit 0)) (Seq (FrameStore.put ev 64 (Op Sub [ref gl;ref rem]))
 (Seq (FrameStore.put ev 192 (Op Add [FrameCode.field ev 192;ref rem])) success))).
Definition fail := Seq (Raise exception (lit 4)) success.
Definition borrow :=DecCall tot One add [ref sg;ref gl] (conditional tot use fail).
Definition debit :=Dec sg One (FrameCode.field ev 72) (Dec gl One (FrameCode.field ev 64) (conditional sg pay borrow)).
Definition shift :=
 Seq (FrameStore.put ev 64 (Op Add [FrameCode.field ev 64;ref from_gl]))
 (Seq (FrameStore.put ev 192 (Op Sub [ref spill;ref from_gl]))
 (Seq (FrameStore.put ev 72 (Op Add [FrameCode.field ev 72;Op Sub [ref amount;ref from_gl]])) success)).
Definition credit :=Dec spill One (FrameCode.field ev 192) (DecCall from_gl One smaller [ref amount;ref spill] shift).
Lemma debit_code :routine guestFn_charge_state_gas=debit.
Proof. reflexivity. Qed.
Lemma credit_code :routine guestFn_credit_state_gas_refund=credit.
Proof. reflexivity. Qed.
Lemma floor x y s key :has key x s->has amount y s->
 Contract.test s (Cmp NotLower (ref key) (ref amount)) (w2n y<=?w2n x).
Proof.
 intros X Y. pose proof (WordData.compare s NotLower _ _ _ _ (var _ _ _ X) (var _ _ _ Y)) as B.
 cbn [word_cmp] in B;rewrite word_lo_w2n in B. rewrite N.ltb_antisym,Bool.negb_involutive in B. exact B.
Qed.
Lemma choose key p q s x y r t :has key x s->has amount y s->
 (forall u,run p s None u->False)->run (conditional key p q) s r t->
 (w2n y<=w2n x /\ run p s r t) \/ (w2n x<w2n y /\ run q s r t).
Proof.
 intros X Y M E. pose proof (floor _ _ _ _ X Y) as K.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W H]|(u&H&G)];
 pose proof (Unpack.choice _ _ _ _ _ _ _ K H) as V0;destruct (w2n y<=?w2n x) eqn:B.
 - apply N.leb_le in B;left;auto.
 - contradiction (W (proj1 (LoopCases.skip _ _ _ V0))).
 - exfalso;exact (M _ V0).
 - apply N.leb_gt in B;destruct (LoopCases.skip _ _ _ V0) as [_ ->];right;auto.
Qed.
Definition exact2 (name:funname) (op:word 64->word 64->word 64) :=
 forall s x y r t,from s name [V x;V y] r t->r=Some (panSem.Return (V (op x y))) /\ image t=image s.
Lemma pure name op key e (e2:exp 64) p s x y r t : exact2 name op->proper s->gives s e x->gives s e2 y->
 run (DecCall key One name [e;e2] p) s r t->
 exists (g:VM) u,proper g /\ image g=image s /\ has key (op x y) g /\
 (forall (j:varname) w,j<>key->has j w s->has j w g) /\ run p g r u /\ image t=image u.
Proof.
 intros M C X Y E. destruct (binding_run _ _ _ _ _ _ _ _ C E)
   as (u&z&(vs&F&A)&R). cbn [OPT_MMAP] in F;unfold gives in X,Y;rewrite X,Y in F;injection F as <-.
 destruct (M _ _ _ _ _ A) as [-> K].
 destruct R as [(v&h&J&_&B&->)|(H&_ )];[|contradiction].
 injection J as <-. exists (Meter.later s key (V (op x y)) u),h.
 split;[exact (from_end s _ _ _ _ C A)|split;[exact K|split;[apply WordData.local|split]]].
 - intros j w D H;exact (CellVars.later s u _ _ _ _ D H).
 - split;[exact B|reflexivity].
Qed.
