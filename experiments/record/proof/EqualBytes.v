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
From Candidate.Round Require Import Mapped Charge WordData Under Contract AtCall Buffers.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma compare k e x p : @storeStep HostMemory k p ->
 @storeStep HostMemory k (Seq (If e (panLang.Return x) Skip) p).
Proof.
 intros A s i n r t H E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (injection E as R T;subst;repeat split;try reflexivity;discriminate).
 destruct (negb _);rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 - destruct (eval s x);[destruct (_<=?_)|];injection E as R T;subst;
   repeat split;try reflexivity;discriminate.
 - exact (A _ _ _ _ _ H E).
Qed.
Ltac slide := repeat first [apply store_end|apply compare].
Theorem equality : @Events.linear HostMemory (routine guestFn_memeq).
Proof.
 cbn [routine guestFn_memeq body]. apply initial_loop;
 repeat first [apply phase_seq | apply phase_choose | apply phase_skip | apply phase_return
 | apply phase_loop with (k:=32); [lia|apply guard_chunk;lia|slide]
 | apply phase_loop with (k:=8); [lia|apply guard_chunk;lia|slide]
 | apply phase_loop with (k:=1); [lia|apply guard_remains|slide] ].
Qed.
Lemma known e f n : n+32<2^64 -> demand (fun _=>True) equalName [e;f;lit n] n.
Proof.
 intros B s C _ args p loc ret E F.
 cbn [OPT_MMAP lit eval] in E. destruct (eval s e),(eval s f);try discriminate E.
 injection E as E;subst args.
 unfold lookup_code in F;rewrite equal_binding in F.
 cbn [binding guestFn_memeq] in F;destruct (_ && _)%bool in F;[|discriminate F].
 injection F as X Z V0;subst.
 match goal with |- clock ?s0<=_ =>exact (equality s0 n eq_refl B) end.
Qed.
Lemma read32 x sh e f p b : bound p b ->
 bound (DecCall x sh equalName [e;f;lit 32] p) (1+32+b).
Proof.
 intros B. apply Under.start. eapply AtCall.priced;[apply known;lia|exact B].
Qed.
