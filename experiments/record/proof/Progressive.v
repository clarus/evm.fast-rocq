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
From Candidate.Round Require Import Mapped Charge Progress Estimate Halve Under Foundation Merkle Bindings ChunkStep Geometric.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (P Q:Inv).
Lemma sequence P Q p q a b : under P p a ->
 (forall s t, proper s -> P s -> evaluate (p,s)=(None,t) -> Q t) ->
 under Q q b -> under P (Seq p q) (a+b).
Proof.
 intros A T B s H C. specialize (A _ H C).
 rewrite evaluate_unfold;cbn [evaluate_body]. rewrite fix_clock_evaluate.
 destruct (evaluate (p,s)) as [[v|] t] eqn:E;cbn [snd] in *;[lia|].
 specialize (B t (proper_end _ _ _ _ E H) (T _ _ H C E));lia.
Qed.
Lemma stayed p : motion unitUp counter p=Some false ->
 forall s t, proper s -> grows s -> evaluate (p,s)=(None,t) -> limited t.
Proof.
 intros M s t H G E. destruct (small_count s G) as (n&W&L).
 pose proof (proj2 (MotionProof.sound unitUp counter p false M (n2w n) s None t W E I)) as K.
 unfold limited. rewrite (value_at t counter n K ltac:(lia));exact L.
Qed.
Definition progressivePrice :=
 1+0+(1+2+(1+2+(16*(1+chunk_ticks)+(33+(16*(1+1)+(33+(1+0+0))))))).
Definition progressiveName := strlit "merkleize_progressive".
Theorem price : bound (routine guestFn_merkleize_progressive) progressivePrice.
Proof.
 cbn [routine guestFn_merkleize_progressive body]. unfold progressivePrice.
 apply after;[exact priced_heap_mark|].
 do 2 (apply after;[exact priced_alloc|]).
 apply start_sequence.
 eapply (sequence _ grows);[apply batch_price| |].
 - intros s t C G E. exact (batch_done _ _ _ _ C G E).
 - apply (then_under _ limited).
   + apply (estimate_sound _ foundation_ok);reflexivity.
   + intros s t H G E. refine (stayed _ _ _ _ H G E). reflexivity.
   + apply (sequence _ (fun _=>True));[apply second;[reflexivity|apply (estimate_sound _ foundation_ok);reflexivity]|auto|].
     apply forget,(estimate_sound _ foundation_ok);reflexivity.
Qed.
Theorem cost : callee progressiveName progressivePrice.
Proof. exact (as_callee _ _ _ code_merkleize_progressive price). Qed.
Eval vm_compute in progressivePrice.
