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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite.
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
Lemma code_add_sat : FLOOKUP installed (strlit "add_sat")=Witness.binding guestFn_add_sat.
Proof. exact (eq_refl (Witness.binding guestFn_add_sat) <: FLOOKUP installed (strlit "add_sat")=Witness.binding guestFn_add_sat). Qed.
Lemma code_charge_state_gas : FLOOKUP installed (strlit "charge_state_gas")=Witness.binding guestFn_charge_state_gas.
Proof. exact (eq_refl (Witness.binding guestFn_charge_state_gas) <: FLOOKUP installed (strlit "charge_state_gas")=Witness.binding guestFn_charge_state_gas). Qed.
Lemma code_credit_state_gas_refund : FLOOKUP installed (strlit "credit_state_gas_refund")=Witness.binding guestFn_credit_state_gas_refund.
Proof. exact (eq_refl (Witness.binding guestFn_credit_state_gas_refund) <: FLOOKUP installed (strlit "credit_state_gas_refund")=Witness.binding guestFn_credit_state_gas_refund). Qed.
Definition add := strlit "add_sat".
Definition smaller := strlit "min".
Definition arg1 := strlit "a".
Definition arg2 := strlit "b".
Definition value := strlit "s".
Definition clamp x y := if w2n (word_add x y)<?w2n x then W ReachGuard.last else word_add x y.
Definition low x y := if w2n x<?w2n y then x else y.
Lemma top x y :w2n (clamp x y)=N.min ReachGuard.last (w2n x+w2n y).
Proof.
 pose proof (word_span x);pose proof (word_span y).
 unfold clamp,word_add. rewrite w2n_n2w. change (dimword 64) with (2^64).
 unfold ReachGuard.last.
 destruct (N.lt_ge_cases (w2n x+w2n y) (2^64)) as [Ht|Ht].
 - rewrite N.mod_small by lia. rewrite (proj2 (N.ltb_ge (w2n x+w2n y) (w2n x)) ltac:(lia)).
   rewrite w2n_n2w,N.mod_small;[lia|change (dimword 64) with (2^64);lia].
 - assert (A:(w2n x+w2n y) mod 2^64=w2n x+w2n y-2^64).
   { symmetry. apply N.mod_unique with (q:=1);lia. }
   rewrite A,(proj2 (N.ltb_lt (w2n x+w2n y-2^64) (w2n x)) ltac:(lia)),natural;lia.
Qed.
Lemma sat x y :w2n (clamp x y)<=w2n x+w2n y.
Proof. rewrite top;lia. Qed.
Lemma zero x y :w2n x>0->w2n (clamp x y)>0.
Proof. rewrite top;unfold ReachGuard.last;lia. Qed.
Lemma small x y :w2n (low x y)=N.min (w2n x) (w2n y).
Proof. unfold low;destruct (w2n x<?w2n y) eqn:B;[apply N.ltb_lt in B|apply N.ltb_ge in B];lia. Qed.
Definition choose e (h0 l0 r0:exp 64) :=
 Seq (If (Cmp Lower e h0) (panLang.Return l0) Skip) (panLang.Return r0).
Lemma select s e (h0 l0 r0:exp 64) x y a b r t :
 gives s e x->gives s h0 y->gives s l0 a->gives s r0 b->
 run (choose e h0 l0 r0) s r t->
 r=Some (panSem.Return (V (if w2n x<?w2n y then a else b))) /\ image t=image s.
Proof.
 intros X Y A B E. pose proof (WordData.compare s Lower _ _ _ _ X Y) as K. cbn [word_cmp] in K;rewrite word_lo_w2n in K.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W H]|(u&H&G)];
 pose proof (Unpack.choice _ _ _ _ _ _ _ K H) as V0;destruct (w2n x<?w2n y).
 - destruct (LoopCases.ret _ _ _ _ _ A V0) as [-> ->];split;reflexivity.
 - contradiction (W (proj1 (LoopCases.skip _ _ _ V0))).
 - destruct (LoopCases.ret _ _ _ _ _ A V0) as [D _];discriminate D.
 - destruct (LoopCases.skip _ _ _ V0) as [_ ->].
   destruct (LoopCases.ret _ _ _ _ _ B G) as [-> ->];split;reflexivity.
Qed.
Lemma minimum s x y r t :from s smaller [V x;V y] r t->
 r=Some (panSem.Return (V (low x y))) /\ image t=image s.
Proof.
 intros (p&l0&ret0&L&E&_).
 unfold lookup_code,smaller in L;rewrite code_min in L. cbn [Witness.binding guestFn_min] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p l0 ret0.
 match type of E with run _ ?g _ _ =>
 exact (select g (ref arg1) (ref arg2) (ref arg1) (ref arg2) x y x y r t eq_refl eq_refl eq_refl eq_refl E) end.
Qed.
Lemma combine s x y r t :has arg1 x s->has arg2 y s->run (routine guestFn_add_sat) s r t->
 r=Some (panSem.Return (V (clamp x y))) /\ image t=image s.
Proof.
 intros X Y E. cbn [routine guestFn_add_sat panLang.body] in E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (WordData.add _ _ _ _ _ (var _ _ _ X) (var _ _ _ Y)) E) as (h&G&->).
 set (g:=set_var value (V (word_add x y)) s).
 exact (select g (ref value) (ref arg1) (lit ReachGuard.last) (ref value) (word_add x y) x _ _ _ _
 (WordData.local _ _ _) (FrameFields.other s value arg1 _ _ ltac:(discriminate) X) (lit_ok _ _) (WordData.local _ _ _) G).
Qed.
Theorem added s x y r t :from s add [V x;V y] r t->
 r=Some (panSem.Return (V (clamp x y))) /\ image t=image s.
Proof.
 intros (p&l0&ret0&L&E&_).
 unfold lookup_code,add in L;rewrite code_add_sat in L. cbn [Witness.binding guestFn_add_sat] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p l0 ret0.
 match type of E with run _ ?g _ _ =>exact (combine g x y _ _ eq_refl eq_refl E) end.
Qed.
