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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards WordData Cyclic Volume WalkCost HeaderReturn BlockCode Catch.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Implicit Types (base:word 64).
Definition name := strlit "rlp_validate_items".
Definition price base n := 1+0+(1+ticks base n+1+(1+0+0)).
Lemma small base n : price base n=20+32*volume base n.
Proof. unfold price,ticks;lia. Qed.
Theorem body_price base n s :
 proper s -> n<2^64 -> has ptr base s -> has len (W n) s ->
 cert s (routine guestFn_rlp_validate_items) (price base n) (fun _=>True) any.
Proof.
 intros C U A L. cbn [routine guestFn_rlp_validate_items body]. unfold price.
 eapply Invoke.call;[exact (mark _ C)|]. intros v t D.
 eapply let_in;[reflexivity|]. eapply (Contract.seq _ _ _ _ _ proper).
 - eapply handled.
   + exact D.
   + eapply (target_price base n).
     * exact D.
     * exact U.
     * apply var;do 2 (apply fresh_scope;[discriminate|]);exact A.
     * apply var;do 2 (apply fresh_scope;[discriminate|]);exact L.
   + intros u z H. eapply (invoke_then _ _ _ 0 0);[apply release;exact H|].
     intros;apply raised.
   + intros u H;exact H.
 - intros u H. eapply invoke_then;[apply release;exact H|]. intros;apply arbitrary_ret.
Qed.
Theorem call_price base n s x y :
 proper s -> n<2^64 -> gives s x base -> gives s y (W n) ->
 target s name [x;y] (price base n) any.
Proof.
 intros C U X Y. apply target_ok;[exact C|]. intros args p loc ret A L.
 cbn [OPT_MMAP] in A. unfold gives in X,Y. rewrite X,Y in A;injection A as J;subst args.
 unfold lookup_code,name in L. rewrite code_rlp_validate_items in L.
 change (binding guestFn_rlp_validate_items) with
  (Some ([(ptr,One);(len,One)],(routine guestFn_rlp_validate_items,One))) in L.
 cbn beta iota in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q G K;subst. apply body_price;[exact C|exact U|reflexivity|reflexivity].
Qed.
