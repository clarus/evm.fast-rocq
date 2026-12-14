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
From Candidate.Round Require Import Mapped WordData Under Contract Invoke Iteration NormalBits ShiftMask DivideData.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition answer s n v t := still s t /\ exists j, v=V (W j) /\ tight n j 1.
Theorem cost s n : has x (W n) s -> 0<n<2^32 ->
 cert s (routine guestFn_nlz32) 0 (fun _=>True) (answer s n).
Proof.
 intros A B. cbn [routine guestFn_nlz32 body].
 eapply let_in;[exact (lit_ok s 0)|].
 eapply (Contract.seq _ _ _ 0 0 (range s n 16 false)).
 - apply (one 16 n s _ false);[lia|]. split;[apply (still_id s)|]. exists 0;split;[apply WordData.local|].
   unfold tight. rewrite N.pow_0_r,N.mul_1_r. split;[change (0<=0 /\ 1<=n<2^32);lia|].
   intros;apply fresh_scope;[discriminate|assumption].
 - intros t H. eapply (Contract.seq _ _ _ 0 0 (range s n 8 false));[apply (one 8 n s _ false);[lia|exact H]|].
   intros u J. eapply (Contract.seq _ _ _ 0 0 (range s n 4 false));[apply (one 4 n s _ false);[lia|exact J]|].
   intros t' K. eapply (Contract.seq _ _ _ 0 0 (range s n 2 false));[apply (one 2 n s _ false);[lia|exact K]|].
   intros u' L. eapply (Contract.seq _ _ _ 0 0 (range s n 1 true));[apply (one 1 n s _ true);[lia|exact L]|].
   intros v (S&j&C&D&_). eapply Contract.done;[exact (WordData.var _ _ _ C)|].
   split;[exact S|exists j;auto].
Qed.
Definition name := strlit "nlz32".
Lemma aim s e n : proper s -> gives s e (W n) -> 0<n<2^32 ->
 target s name [e] 0 (answer s n).
Proof.
 intros C U H. apply target_ok;[exact C|].
 intros args p loc ret E L. cbn [OPT_MMAP] in E. unfold gives in U;rewrite U in E.
 injection E as E;subst args. unfold lookup_code,name in L;rewrite code_nlz32 in L.
 cbn [binding guestFn_nlz32] in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q T Y;subst.
 eapply refine_result;[apply (cost _ n);[reflexivity|exact H]|auto|].
 intros a u [S P];split;[exact S|assumption].
Qed.
