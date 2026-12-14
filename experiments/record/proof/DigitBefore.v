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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration Cyclic ZeroProduct ZeroCalls Carried DigitFlow DigitStore DigitOut DigitLength LastDigit DigitBounds DigitCall DigitMemory DigitState.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (a w:word 64).
Lemma frame a p s t : motion unitUp dq p=Some false -> motion unitUp dr p=Some false ->
 motion unitUp vp p=Some false -> motion unitUp leftLen p=Some false -> motion unitUp lim p=Some false ->
 counts a s -> evaluate (p,s)=(None,t) ->
 anchor a t ->
 (forall n w,1<=n<=8 -> saved a (top n) w s -> saved a (top n) w t) -> counts a t.
Proof.
 intros A B C D F [[Z [Q [R V0]]] (n&m&N&M&[H (d&L&Y)]&U)] E P X.
 split;[split;[exact P|split;[exact (DigitFlow.remains _ _ _ _ _ A Q E)|split;[exact (DigitFlow.remains _ _ _ _ _ B R E)|exact (DigitFlow.remains _ _ _ _ _ C V0 E)]]]|].
 exists n,m;split;[exact (DigitFlow.remains _ _ _ _ _ F N E)|].
 split;[exact (DigitFlow.remains _ _ _ _ _ D M E)|]. split;[split;[assumption|exists d;auto]|assumption].
Qed.
Lemma after_i a s z : counts a s -> counts a (set_var ix z s).
Proof.
 intros [[P [Q [R D]]] (n&m&N&M&[H (d&L&Y)]&U)].
 split;[split;[exact P|split;[|split];apply fresh_scope;[discriminate|assumption|discriminate|assumption|discriminate|assumption]]|].
 exists n,m;split;[apply fresh_scope;[discriminate|assumption]|].
 split;[apply fresh_scope;[discriminate|assumption]|].
 split;[split;[assumption|exists d;split;[assumption|exact Y]]|assumption].
Qed.
Lemma renew a x k base : x<>ix -> base+k*8<=560 -> k<2^64 ->
 (forall s,terrain a s -> has x (plus a base) s) ->
 normal (counts a) (zeros x k) (counts a).
Proof.
 intros X L K D s t P H E.
 destruct H as [T F]. destruct T as [Z R].
 assert (keep:forall n w,1<=n<=8 -> saved a (top n) w s ->
  anchor a t /\ saved a (top n) w t).
 { intros n w N W0.
   exact (proj2 (fill x a base (top n) w k X ltac:(unfold top;lia) ltac:(unfold top;lia) K
   s t P (conj (D s (conj Z R)) (conj Z W0)) E)). }
 eapply frame;[| | | | |exact (conj (conj Z R) F)|exact E| |];try reflexivity.
 - destruct F as (n&m&_&_&[H (d&_&Y)]&_). exact (proj1 (keep _ _ H Y)).
 - intros n w H Y. exact (proj2 (keep _ _ H Y)).
Qed.
Definition guard f xs := If (Cmp Lower (ref leftLen) (ref lim)) (Call None f xs) Skip.
Lemma guard_pass a f xs : normal (counts a) (guard f xs) (passed a).
Proof.
 intros s t C [R (n&m&N&M&B&U)] E.
 pose proof (WordData.lower s (ref leftLen) (ref lim) m n M N ltac:(lia)
   ltac:(unfold leading in B;lia)) as D.
 unfold Contract.test in D;unfold guard in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite D in E;destruct (m<?n) eqn:L.
 - change (evaluate (Call None f xs,s)=(None,t)) in E. exfalso;exact (DigitCall.tail _ _ _ _ E).
 - change (evaluate (Skip,s)=(None,t)) in E. rewrite evaluate_unfold in E. injection E as E;subst t.
   split;[split;[exact R|exists n,m;auto]|].
   rewrite (numeric _ _ _ N),(numeric _ _ _ M),!natural by (unfold leading in *;lia).
   apply N.ltb_ge;assumption.
Qed.
Lemma preserve a p : motion unitUp leftLen p=Some false -> motion unitUp lim p=Some false ->
 normal (counts a) p (counts a) -> normal (passed a) p (passed a).
Proof.
 intros L N H s t C [S A] E;split;[exact (H _ _ C S E)|].
 destruct S as [_ (n&m&B&D&_)].
 rewrite (numeric _ _ _ B),(numeric _ _ _ D) in A.
 rewrite (numeric _ _ _ (DigitFlow.remains _ _ _ _ _ N B E)),(numeric _ _ _ (DigitFlow.remains _ _ _ _ _ L D E));assumption.
Qed.
Lemma reset a : normal (counts a) (Assign Local ix (lit 0)) (counts a).
Proof.
 intros s t _ H E;rewrite (assigned _ _ _ _ _ (lit_ok s 0) E);apply after_i;assumption.
Qed.
