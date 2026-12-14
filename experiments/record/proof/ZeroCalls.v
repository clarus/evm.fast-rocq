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
From Candidate.Round Require Import Mapped WordData Under Contract Invoke Iteration DivideCode ZeroProduct.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition contains s x (v0:v 64) := FLOOKUP (locals s) x=Some v0.
Definition read s e (v0:v 64) := eval s e=Some v0.
Ltac resolve L p loc ret fn code :=
 unfold lookup_code in L;rewrite code in L;
 cbn [binding fn] in L;destruct (_ && _)%bool in L;[|discriminate L];
 injection L as Q0 T0 R0;subst p loc ret.
Lemma mul_low s a b (w:word 64) : proper s -> read s a z -> read s b (V w) ->
 target s (strlit "mul64x64") [a;b] 0 (exact_value pair).
Proof.
 intros P A B. apply target_ok;[exact P|]. intros args p loc ret E L.
 cbn [OPT_MMAP] in E. unfold read in A,B;rewrite A,B in E. injection E as E;subst args.
 resolve L p loc ret guestFn_mul64x64 code_mul64x64. eapply mul64 with (w:=w);reflexivity.
Qed.
Lemma product s (w:word 64) : proper s -> contains s da zero -> contains s db (quad w) ->
 cert s (routine guestFn_u256_mul) 1 (fun _=>True) (exact_value zero).
Proof.
 intros P A B. unfold contains,da in A;unfold contains,db in B.
 cbn [routine guestFn_u256_mul body].
 eapply Contract.cases with (k:=true);[unfold Contract.test;cbn [eval OPT_MMAP];rewrite A,B;reflexivity| |discriminate].
 intros _. eapply Invoke.call with (a:=0) (b:=0) (S:=exact_value pair).
 - eapply mul_low with (w:=w);[exact P|unfold read;cbn [eval];rewrite A;reflexivity|unfold read;cbn [eval];rewrite B;reflexivity].
 - intros v t ->. eapply Contract.done with (a:=zero);[localize;reflexivity|reflexivity].
Qed.
Lemma mul s a b (w:word 64) : proper s -> read s a zero -> read s b (quad w) ->
 target s (strlit "u256_mul") [a;b] 1 (exact_value zero).
Proof.
 intros P A B. apply target_ok;[exact P|]. intros args p loc ret E L.
 cbn [OPT_MMAP] in E. unfold read in A,B;rewrite A,B in E. injection E as E;subst args.
 resolve L p loc ret guestFn_u256_mul code_u256_mul.
 apply product with (w:=w);[exact P|reflexivity|reflexivity].
Qed.
Lemma from_word s x w : proper s -> gives s x w ->
 target s (strlit "u256_from_word") [x] 0 (exact_value (quad w)).
Proof.
 intros P A. apply target_ok;[exact P|]. intros args p loc ret E L.
 cbn [OPT_MMAP] in E. unfold gives in A;rewrite A in E. injection E as E;subst args.
 resolve L p loc ret guestFn_u256_from_word code_u256_from_word.
 apply Contract.done with (a:=quad w);reflexivity.
Qed.
Lemma is_zero s x : proper s -> read s x zero ->
 target s (strlit "u256_is_zero") [x] 0 (exact_value (V (W 1))).
Proof.
 intros P A. apply target_ok;[exact P|]. intros args p loc ret E L.
 cbn [OPT_MMAP] in E. unfold read in A;rewrite A in E. injection E as E;subst args.
 resolve L p loc ret guestFn_u256_is_zero code_u256_is_zero.
 eapply Contract.cases with (k:=true);[reflexivity| |discriminate].
 intros _. apply Contract.done with (a:=V (W 1));reflexivity.
Qed.
Lemma divide0 s : contains s db zero ->
 cert s (routine guestFn_u256_divmod) 0 (fun _=>True) (exact_value twice).
Proof.
 intros B. unfold contains,db in B.
 cbn [routine guestFn_u256_divmod body].
 eapply Contract.cases with (k:=true);[unfold Contract.test;cbn [eval OPT_MMAP];rewrite B;reflexivity| |discriminate].
 intros _. apply Contract.done with (a:=twice);reflexivity.
Qed.
Lemma divmod s a b : proper s -> read s b zero ->
 target s (strlit "u256_divmod") [a;b] 0 (exact_value twice).
Proof.
 intros P B. apply target_ok;[exact P|]. intros args p loc ret E L.
 cbn [OPT_MMAP] in E. unfold read in B;rewrite B in E.
 destruct (eval s a);[|discriminate E]. injection E as E;subst args.
 resolve L p loc ret guestFn_u256_divmod code_u256_divmod. apply divide0;reflexivity.
Qed.
Lemma divide s a b : proper s -> read s b zero ->
 target s (strlit "u256_div") [a;b] 1 (exact_value zero).
Proof.
 intros P B. apply target_ok;[exact P|]. intros args p loc ret E L.
 cbn [OPT_MMAP] in E. unfold read in B;rewrite B in E.
 destruct (eval s a);[|discriminate E]. injection E as E;subst args.
 resolve L p loc ret guestFn_u256_div code_u256_div.
 eapply Invoke.call with (a:=0) (b:=0) (S:=exact_value twice).
 - apply divmod;[exact P|reflexivity].
 - intros v' t ->. eapply Contract.done with (a:=zero);[localize;reflexivity|reflexivity].
Qed.
