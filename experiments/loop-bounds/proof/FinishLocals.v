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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Triple Carried.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode.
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
Import StateGas CoreWrites.
Import InheritCode.
Import RefundChoice.
Import InheritCost.
Import FinishCode.

Fixpoint unchanged p :=
 match p with
 | Skip|Call (Some (None,None)) _ _ =>true
 | Seq l r|If _ l r =>unchanged l && unchanged r
 | Dec _ _ _ a | DecCall _ _ _ _ a=>unchanged a
 | _=>false end.
Lemma same key p : unchanged p=true->Carried.keeps key p.
Proof.
 revert p. fix IH 1. intros p A.
 destruct p as [|x sh e q|k y e| | | | |l q|e l q|e q| | |k f xs|x sh f xs q| | | | | | |];
 cbn [unchanged] in A;try discriminate A.
 - apply Carried.base;reflexivity.
 - destruct (decide (x=key)) as [->|D];[apply Carried.base;cbn [Frame.preserves];destruct (decide _);congruence|].
   apply Carried.declared;[exact D|apply IH,A].
 - apply Bool.andb_true_iff in A as [L R]. apply Carried.seq;apply IH;assumption.
 - apply Bool.andb_true_iff in A as [L R]. intros s t E.
   destruct (FrameFields.fork _ _ _ _ _ _ (conj E normal)) as (w&_&U).
   destruct (negb _);[exact (IH _ L _ _ (proj1 U))|exact (IH _ R _ _ (proj1 U))].
 - destruct k as [[[dest|] [handler|]]|];try discriminate A. apply Carried.base;reflexivity.
 - destruct (decide (x=key)) as [->|D];[|apply Carried.called;[exact D|apply IH,A]].
   intros s t E. destruct (Carried.action _ _ _ _ _ _ _ E) as (a&u&v&->&_).
   unfold Frame.same;cbn [Contract.restore set_locals locals].
   rewrite FLOOKUP_pan_res_var_thm;destruct (decide _);congruence.
Qed.
Lemma kept p s t :unchanged p=true->run p s None t->forall key w,has key w s->has key w t.
Proof. intros M E key w H;unfold has;rewrite (same key _ M _ _ (proj1 E));exact H. Qed.
Definition filled m g key s i := has key (read m (cont g) i) s.
Definition saved_marks m g s :=filled m g mark s 48 /\ filled m g frame_mark s 56.
Definition output m g s :=filled m g start s 72 /\ filled m g size s 80.
Definition shape m g s :=has child (exec g) s /\ saved_marks m g s /\ output m g s.
Definition opened m g f s :=shape m g s /\ has record (cont g) s /\ has parent (exec f) s.
Lemma transfer m g s t : (forall key w,has key w s->has key w t)->shape m g s->shape m g t.
Proof.
 intros M [A [[B C] [D E]]]. unfold shape,saved_marks,output,filled;repeat split;apply M;assumption.
Qed.
Lemma load s key i p b r t :has record b s->run (Dec key One (at_key record i) p) s r t->
 exists u,run p (set_var key (V (read (image s) b i)) s) r u /\ image t=image u.
Proof.
 intros A H. destruct (Unpack.scope _ _ _ _ _ _ _ H) as (v&u&E&_&G&->).
 rewrite (found _ _ _ _ _ A E) in G. exists u;split;[exact G|reflexivity].
Qed.


Definition details m g f s :=opened m g f s /\ filled m g kind s 16 /\ filled m g msg s 40.
Theorem arguments s f g fs r t :proper s->chain (image s) g (f::fs)->run body s r t->
 exists u h,proper u /\ image u=image s /\ details (image s) g f u /\ run run_child u r h /\ image t=image h.
Proof.
 intros P C H. destruct C as [[E F] [_ [K _]]].
 assert (A:read (image s) (cont g) 0=exec f) by (inversion K;assumption).
 destruct (LoopCases.scope record One (Var Global cc) _ s _ _ _ F H) as (h1&B1&->).
 set (s1:=set_var record (V (cont g)) s) in *.
 destruct (LoopCases.scope child One (Var Global ev) _ s1 _ _ _ E B1) as (h2&B2&->).
 set (s2:=set_var child (V (exec g)) s1) in *.
 destruct (load s2 parent 0 _ (cont g) _ _ eq_refl B2) as (h3&B3&K3).
 set (s3:=set_var parent (V (read (image s2) (cont g) 0)) s2) in *.
 destruct (load s3 kind 16 _ (cont g) _ _ eq_refl B3) as (h4&B4&K4).
 set (s4:=set_var kind (V (read (image s3) (cont g) 16)) s3) in *.
 destruct (load s4 msg 40 _ (cont g) _ _ eq_refl B4) as (h5&B5&K5).
 set (s5:=set_var msg (V (read (image s4) (cont g) 40)) s4) in *.
 destruct (load s5 account 64 _ (cont g) _ _ eq_refl B5) as (h6&B6&K6).
 set (s6:=set_var account (V (read (image s5) (cont g) 64)) s5) in *.
 destruct (load s6 mark 48 _ (cont g) _ _ eq_refl B6) as (h7&B7&K7).
 set (s7:=set_var mark (V (read (image s6) (cont g) 48)) s6) in *.
 destruct (load s7 frame_mark 56 _ (cont g) _ _ eq_refl B7) as (h8&B8&K8).
 set (s8:=set_var frame_mark (V (read (image s7) (cont g) 56)) s7) in *.
 destruct (load s8 start 72 _ (cont g) _ _ eq_refl B8) as (h9&B9&K9).
 set (s9:=set_var start (V (read (image s8) (cont g) 72)) s8) in *.
 destruct (load s9 size 80 _ (cont g) _ _ eq_refl B9) as (h10&B10&K10).
 set (s10:=set_var size (V (read (image s9) (cont g) 80)) s9) in *.
 destruct (load s10 address 88 _ (cont g) _ _ eq_refl B10) as (h11&B11&K11).
 set (s11:=set_var address (V (read (image s10) (cont g) 88)) s10) in *.
 exists s11,h11;split;[exact P|split;[reflexivity|split]].
 - unfold details,opened,shape,output,saved_marks,filled. repeat split;try reflexivity.
   rewrite <-A;reflexivity.
 - split;[exact B11|]. change (image h2=image h11). congruence.
Qed.
