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
From Candidate.Round Require Import Mapped Charge Progress WordData Under HeaderRange DigitBounds DigitWindow DigitPrice AtCall MoreCode Contract.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition leftLen := strlit "mm".
Definition both := tracked leftLen lim 8.
Definition enough s := both s /\ number lim s<=number leftLen s.
Definition name := strlit "divmnu".
Lemma tail f xs s t : evaluate (Call None f xs,s)<>(None,t).
Proof.
 rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (OPT_MMAP _ _);[|discriminate].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|];[|discriminate].
 destruct (clock s=?0);[discriminate|]. rewrite fix_clock_evaluate.
 destruct (evaluate (q,_)) as [[[| | | |v| | ]|] u];try discriminate.
 destruct (negb _);discriminate.
Qed.
Lemma passed f xs s t : both s ->
 evaluate (If (Cmp Lower (ref leftLen) (ref lim)) (Call None f xs) Skip,s)=(None,t) ->
 enough t.
Proof.
 intros H E. destruct H as [(m&A&X) (n&B&Y)].
 pose proof (WordData.compare s Lower _ _ _ _ (WordData.var _ _ _ A) (WordData.var _ _ _ B)) as D.
 unfold Contract.test in D;cbn [word_cmp] in D;rewrite word_lo_w2n in D.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E. rewrite D in E.
 destruct (w2n m<?w2n n) eqn:L.
 - change (evaluate (Call None f xs,s)=(None,t)) in E. exfalso;exact (tail _ _ _ _ E).
 - change (evaluate (Skip,s)=(None,t)) in E. rewrite evaluate_unfold in E. injection E as E;subst t.
   split;[split;[exists m|exists n];auto|].
   rewrite (numeric _ _ _ A),(numeric _ _ _ B). apply N.ltb_ge;assumption.
Qed.
Lemma stable p s t : motion unitUp leftLen p=Some false -> motion unitUp lim p=Some false ->
 enough s -> evaluate (p,s)=(None,t) -> enough t.
Proof.
 intros U V [[(m&A&X) (n&B&Y)] H] E.
 pose proof (proj2 (MotionProof.sound _ _ _ _ U _ _ _ _ A E I)) as J.
 pose proof (proj2 (MotionProof.sound _ _ _ _ V _ _ _ _ B E I)) as K.
 split;[split;[exists m|exists n];auto|].
 rewrite (numeric _ _ _ A),(numeric _ _ _ B) in H. rewrite (numeric _ _ _ K),(numeric _ _ _ J);exact H.
Qed.
Lemma measure m n : w2n (n:word 64)<=w2n (m:word 64) -> w2n m<=8 -> w2n (segment m n)<=9.
Proof.
 intros H L. unfold segment. rewrite <- (id_n m),<- (id_n n).
 rewrite minus_n by lia. unfold W;rewrite word_add_n2w.
 change (w2n (W (w2n m-w2n n+1))<=9). rewrite natural by lia;lia.
Qed.
Lemma divide a b c d :
 demand enough name [a;b;c;ref leftLen;d;ref lim] (ticks 8).
Proof.
 intros s C [[(m&A&X) (n&B&Y)] H] args p loc ret E L.
 rewrite (numeric _ _ _ A),(numeric _ _ _ B) in H.
 cbn [OPT_MMAP] in E. unfold has in A,B. cbn [ref eval] in E;rewrite A,B in E.
 destruct (eval s a),(eval s b),(eval s c),(eval s d);try discriminate E. injection E as E;subst args.
 unfold lookup_code,name in L;rewrite code_divmnu in L.
 cbn [binding guestFn_divmnu] in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q T R;subst. apply short_div;[exact C|].
 exists m,n. split;[reflexivity|]. split;[reflexivity|].
 split;[exact X|split;[exact Y|exact (measure m n H X)]].
Qed.
