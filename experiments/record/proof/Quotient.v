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
From Candidate.Round Require Import Mapped WordData Under HeaderRange Contract Invoke Iteration DivideCode Digit.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition partial (a:v 64) t := exists w z,a=panSem.RStruct [V w;z] /\ w2n w<=max32.
Lemma return_any s x b (Q:Next) (R:Result) :
 (forall v,eval s x=Some v -> R v (empty_locals s)) ->
 cert s (panLang.Return x) b Q R.
Proof.
 intros A. destruct (eval s x) as [v|] eqn:H.
 - eapply Contract.done;[exact H|exact (A _ eq_refl)].
 - apply invalid;intros r t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   rewrite H in E;injection E as U V;subst;auto.
Qed.
Lemma limb s (Q:Next) b : small dq max32 s ->
 cert s (panLang.Return (panLang.RStruct [ref dq;ref dr])) b Q partial.
Proof.
 intros (w&A&B). apply return_any;intros v H.
 unfold has in A. cbn [eval OPT_MMAP ref] in H. rewrite A in H.
 destruct (FLOOKUP _ dr) as [z|];[|discriminate H]. injection H as H;subst.
 exists w,z;auto.
Qed.
Lemma division s : cert s (routine guestFn_div64by32) 32 (fun _=>True) partial.
Proof.
 cbn [routine guestFn_div64by32 body].
 eapply let_in;[exact (lit_ok s 0)|].
 apply Contract.dec;intros a F. eapply let_in;[apply lit_ok|].
 eapply (Contract.seq _ _ _ 32 0 (small dq max32)).
 - eapply iterations with (b:=0) (n:=32) (J:=Digit.run);[|intros;apply Digit.step;assumption|].
   + intros i u (_&_&H) _;exact H.
   + split;[reflexivity|]. split;[apply WordData.local|].
     do 2 (apply fresh;[discriminate|]). apply known;unfold max32;lia.
 - intros t A. exact (limb _ _ _ A).
Qed.
Definition name := strlit "div64by32".
Lemma aim s xs : proper s -> target s name xs 32 partial.
Proof.
 intros C. apply target_ok;[exact C|].
 intros args p loc ret E L. unfold lookup_code,name in L;rewrite code_div64by32 in L.
 cbn [binding guestFn_div64by32] in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q U K;subst. apply division.
Qed.
