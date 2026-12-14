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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances DigitMemory .
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
Import FrameCode FrameFields FrameCall FrameContract.
Implicit Types (b k n:N).
Import Grade.
Implicit Types (l:Level).
Import GradeRules GradeInvoke.
From Candidate Require Import FeeTable.
Import GradeTable.
Implicit Types (D:grades).
Import GradeTable DispatchMap.
From Candidate Require Import RollOption.
From Candidate.Round Require Import LayerBound.
Implicit Types (Q:World->list Pair->Prop).
Import FrameChain Grade GradeTable.
Import LongGrade.
From Galette.HOL.src.combin Require Import combin.
Import FrameStore FrameFields WordData.
Implicit Types (a:word 64) (i j:N) (fs:list Pair).

Lemma code_track_ancestor_access : FLOOKUP installed (strlit "track_ancestor_access")=Witness.binding guestFn_track_ancestor_access.
Proof. exact (eq_refl (Witness.binding guestFn_track_ancestor_access) <: FLOOKUP installed (strlit "track_ancestor_access")=Witness.binding guestFn_track_ancestor_access). Qed.
Definition bs:=strlit "bs".
Definition off:=strlit "offset".
Definition note:=strlit "track_ancestor_access".
Definition change m a x m1:=m1=m \/ m1=write m a 64 x \/ m1=write (write m a 56 (W 1)) a 64 x.
Definition note_rule Q:=forall m f fs,chain m f fs->Q m (f::fs)->ready m->
 exists a,ptr m bs a /\ (forall g,In g (f::fs)->~covers g (plus a 56) /\ ~covers g (plus a 64)) /\
 (forall x m1,change m a x m1->Q m1 (f::fs)).
Lemma first s a x r t e expr:ptr (image s) bs a->has off x s->
 run (If e (Seq (put bs 56 (lit 1)) (put bs 64 (ref off))) (If expr (put bs 64 (ref off)) Skip)) s r t->
 r=None /\ change (image s) a x (image t).
Proof.
 intros A B E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&U);destruct (negb _).
 - destruct (FrameStore.saved _ _ _ _ _ _ _ _ _ A (lit_ok s 1) U) as (h&G&L&H).
   assert (I:ptr (image h) bs a) by (rewrite G;exact A).
   assert (Z:has off x h) by (unfold has;rewrite L;exact B).
   destruct (FrameStore.stored _ _ _ _ _ _ _ _ I (WordData.var _ _ _ Z) H) as [-> [F _]].
   split;[reflexivity|right;right;rewrite F,G;reflexivity].
 - destruct (FrameFields.fork _ _ _ _ _ _ U) as (y&_&F);destruct (negb _).
   + destruct (FrameStore.stored _ _ _ _ _ _ _ _ A (WordData.var _ _ _ B) F) as [-> [H _]].
     split;[reflexivity|right;left;exact H].
   + destruct (LoopCases.skip _ _ _ F) as [-> ->];split;[reflexivity|left;reflexivity].
Qed.
Lemma track s vs r t a :ptr (image s) bs a->from s note vs r t->
 exists x v,r=Some (panSem.Return v) /\ change (image s) a x (image t).
Proof.
 intros G (p&loc&ret&A&F&_). unfold lookup_code,note in A;rewrite code_track_ancestor_access in A.
 cbn [Witness.binding guestFn_track_ancestor_access] in A.
 destruct (_ && _)%bool eqn:B in A;[|discriminate A].
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M. cbn [params] in M.
 destruct vs as [|[[w]| |] [|v vs]];repeat match goal with
 | L:list.LIST_REL _ (_::_) _ |- _ => inversion L;clear L;subst end;
 try solve [discriminate|inversion M|match goal with H:list.LIST_REL _ nil (_::_) |- _=>inversion H end].
 injection A as V0 U Z;subst p loc ret.
 match type of F with run _ ?s0 _ _=>set (m0:=s0) in * end.
 destruct (Unpack.separate _ _ _ _ _ F) as [[W0 H]|(u&H&J)];
 destruct (first m0 a w _ _ _ _ G eq_refl H) as [D X];[contradiction|].
 destruct (Unpack.leave _ _ _ _ J) as (v&_&->&->). exists w,v;auto.
Qed.

Lemma effect m m1 a x fs : change m a x m1->
 (forall g,In g fs->~covers g (plus a 56) /\ ~covers g (plus a 64))->
 FrameFields.reg m1=FrameFields.reg m /\ FrameCongruence.preserved m m1 fs.
Proof.
 intros D H. split;[destruct D as [-> | [-> | ->]];reflexivity|].
 intros g I w A. destruct (H _ I) as [B C].
 destruct D as [-> | [-> | ->]];cbn [write mem];unfold UPDATE;repeat destruct (decide _);subst;try contradiction;reflexivity.
Qed.
Theorem checked Q:note_rule Q->specification (with_guard Q) note Open.
Proof.
 intros M vs s n r t P (f&fs&C&I&->) R F. destruct (M _ _ _ C I R) as (a&G&Z&T).
 destruct (track _ _ _ _ _ G F) as (x&v&->&K).
 destruct (effect _ _ _ _ _ K Z) as [A B].
 destruct (PushWorld.guarded (image s) (image t) _ _ C R
  ltac:(unfold PushWorld.same_key,ptr;rewrite A;auto) B) as (C1&R1&V0).
 exists (total (image t) (f::fs)). split;[|split;[lia|assumption]].
 exists f,fs;split;[exact C1|split;[exact (T _ _ K)|reflexivity]].
Qed.
Definition extended :=derive (line GradeTrap.extended note Open) [strlit "op_blockhash"].
Lemma blockhash : extended (strlit "op_blockhash")=Some Charged.
Proof. vm_cast_no_check (eq_refl (Some Charged)). Qed.
