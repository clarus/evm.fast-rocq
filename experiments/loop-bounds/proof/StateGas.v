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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill.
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
Import Reservoir.
Import Spill.
Lemma code_charge_state_gas : FLOOKUP installed (strlit "charge_state_gas")=Witness.binding guestFn_charge_state_gas.
Proof. exact (eq_refl (Witness.binding guestFn_charge_state_gas) <: FLOOKUP installed (strlit "charge_state_gas")=Witness.binding guestFn_charge_state_gas). Qed.
Lemma code_credit_state_gas_refund : FLOOKUP installed (strlit "credit_state_gas_refund")=Witness.binding guestFn_credit_state_gas_refund.
Proof. exact (eq_refl (Witness.binding guestFn_credit_state_gas_refund) <: FLOOKUP installed (strlit "credit_state_gas_refund")=Witness.binding guestFn_credit_state_gas_refund). Qed.
Inductive shifted m a :World->Prop :=
 | within y :shifted m a (write m a 72 y)
 | exceeds x :w2n x<=w2n (read m a 64)->shifted m a (move_to_spill m a x)
 | restore x y :w2n x<=w2n (read m a 192)->shifted m a (unspill m a x y).
Definition result m a r m1 :=
 (r=Reservoir.ok /\ shifted m a m1) \/ (exists v,r=Some (Exception exception v) /\ m1=m).
Lemma paid s a x r t :ptr (image s) ev a->has sg (read (image s) a 72) s->has amount x s->
 run pay s r t->r=Reservoir.ok /\ shifted (image s) a (image t).
Proof.
 intros P A X E.
 destruct (FrameStore.saved _ _ _ _ _ _ _ _ _ P
 (WordData.sub _ _ _ _ _ (var _ _ _ A) (var _ _ _ X)) E) as (h&L&_&B).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok h 0) B) as [-> ->].
 split;[reflexivity|]. change (shifted (image s) a (image h)). rewrite L. apply within.
Qed.
Lemma pays s a x r t :proper s->ptr (image s) ev a->has sg (read (image s) a 72) s->
 has gl (read (image s) a 64) s->has amount x s->
 run (conditional sg pay borrow) s r t->result (image s) a r (image t).
Proof.
 intros C P A G X E.
 destruct (Reservoir.choose _ _ _ _ _ _ _ _ A X
   (fun u H => ltac:(pose proof (proj1 (paid _ _ _ _ _ P A X H));discriminate)) E)
 as [[_ H]|[L H]];[left;eapply paid;eassumption|].
 destruct (Reservoir.pure _ _ _ _ _ _ _ _ _ _ _ added C (var _ _ _ A) (var _ _ _ G) H)
 as (b1&h&C1&J&Z&I&U&->).
 assert (K:ptr (image b1) ev a) by (rewrite J;exact P).
 assert (D:has gl (read (image b1) a 64) b1) by (rewrite J;apply I;[discriminate|exact G]).
 pose proof (I sg _ ltac:(discriminate) A) as B.
 pose proof (I amount _ ltac:(discriminate) X) as Y.
 destruct (Reservoir.choose _ _ _ _ _ _ _ _ Z Y
   (fun u V0 => ltac:(pose proof (proj1 (applied _ _ _ _ _ _ K D B Y V0));discriminate)) U)
 as [[F W0]|[_ W0]].
 - destruct (applied _ _ _ _ _ _ K D B Y W0) as [-> ->]. rewrite J. left;split;[reflexivity|].
   apply exceeds. rewrite word_sub_w2n;[pose proof (sat (read (image s) a 72) (read (image s) a 64));lia|].
   rewrite word_ls_w2n;apply N.leb_le;lia.
 - destruct (ChargeGas.raised _ _ _ _ _ W0) as (v&->&->). rewrite J. right;exists v;auto.
Qed.


Theorem fee s a x r t :proper s->ptr (image s) ev a->has amount x s->run debit s r t->
 result (image s) a r (image t).
Proof.
 intros C P A E.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&V0&_&M&->).
 rewrite (FrameStore.scalar s _ _ a _ P V0) in M.
 set (w:=read (image s) a 72) in *.
 set (s0:=set_var sg (V w) s) in *.
 destruct (Unpack.scope _ _ _ _ _ _ _ M) as (z&h&Z&_&U&->).
 rewrite (FrameStore.scalar s0 _ _ a _ P Z) in U.
 set (s1:=set_var gl (V (read (image s0) a 64)) s0) in *.
 exact (pays s1 a x r h C P (FrameFields.other s0 gl sg _ _ ltac:(discriminate) (WordData.local _ _ _))
  (WordData.local _ _ _)
  (FrameFields.other s0 gl amount _ _ ltac:(discriminate)
   (FrameFields.other s sg amount _ _ ltac:(discriminate) A)) U).
Qed.
Theorem regain s a x r t :proper s->ptr (image s) ev a->has amount x s->run credit s r t->
 result (image s) a r (image t).
Proof.
 intros C P A E.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&V0&_&M&->).
 rewrite (FrameStore.scalar s _ _ a _ P V0) in M.
 set (w:=read (image s) a 192) in *.
 set (s0:=set_var spill (V w) s) in *.
 assert (Y:has spill w s0) by apply WordData.local.
 assert (X:has amount x s0) by (apply FrameFields.other;[discriminate|exact A]).
 destruct (Reservoir.pure _ _ _ _ _ _ s0 _ _ _ _ minimum C (var _ _ _ X) (var _ _ _ Y) M)
 as (b1&h&C1&J&Z&I&U&L).
 assert (K:ptr (image b1) ev a) by (rewrite J;exact P).
 assert (D:has spill (read (image b1) a 192) b1) by (rewrite J;apply I;[discriminate|exact Y]).
 destruct (refunded _ _ _ _ _ _ K D Z (I amount _ ltac:(discriminate) X) U) as [-> (y&F)].
 change (result (image s0) a Reservoir.ok (image u)).
 rewrite L,F,J. left;split;[reflexivity|]. apply restore. rewrite small. unfold w,s0.
 change (N.min (w2n x) (w2n (read (image s) a 192))<=w2n (read (image s) a 192)). lia.
Qed.


Theorem effect s a name vs r t :
 (name=take \/ name=give)->proper s->ptr (image s) ev a->from s name vs r t->result (image s) a r (image t).
Proof.
 intros N C P (p&loc&ret&A&F&_). unfold lookup_code in A.
 destruct N as [-> | ->];try unfold take in A;try unfold give in A;[rewrite code_charge_state_gas in A|rewrite code_credit_state_gas_refund in A];
 cbn [Witness.binding guestFn_charge_state_gas guestFn_credit_state_gas_refund] in A;
 destruct (_ && _)%bool eqn:B in A;try discriminate A;
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M;cbn [params] in M;
 destruct vs as [|[[w]| |] [|v vs]];repeat match goal with
 | L:list.LIST_REL _ (_::_) _ |- _ => inversion L;clear L;subst end;
 try solve [discriminate|inversion M|match goal with H:list.LIST_REL _ nil (_::_) |- _=>inversion H end];
 injection A as K L U;subst p loc ret.
 - match type of F with run _ ?g _ _ =>exact (fee g a w _ _ C P eq_refl F) end.
 - match type of F with run _ ?g _ _ =>exact (regain g a w _ _ C P eq_refl F) end.
Qed.
