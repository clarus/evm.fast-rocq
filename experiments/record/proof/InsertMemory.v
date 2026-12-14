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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow SavedLists RecordIO ReadOnly FiniteWalk Projected Echo Falls Octets Meter Scoped MoreCode BlockCode InsertCode TrieCost Erode Orbit InsertState DeletePrice InsertLocal .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Implicit Types (m n:Mem) (w z a b:word 64).
Import WordData.
Lemma minimum : ReadOnly.pure (strlit "min").
Proof.
 eapply ReadOnly.bind;[exact code_min|]. cbn [routine guestFn_min body]. ReadOnly.inspect ltac:(fail).
Qed.
Lemma prefix : ReadOnly.pure (strlit "common_prefix_length").
Proof.
 eapply ReadOnly.bind;[exact code_common_prefix_length|]. cbn [routine guestFn_common_prefix_length body].
 ReadOnly.inspect ltac:(exact minimum).
Qed.
Definition clears p := forall s r t,evaluate (p,s)=(r,t)-> Erode.link s t.
Lemma write e : clears (Store e (lit 0)).
Proof.
 intros s r t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (injection E as R T;subst;apply Erode.id).
 change (eval s (lit 0)) with (Some (V (W 0))) in E.
 cbn [V ValWord flatten mem_stores] in E;unfold mem_store in E.
 destruct (classical_dec _);injection E as R T;subst;[split;[reflexivity|apply Erode.erase]|apply Erode.id].
Qed.
Lemma seq p q : clears p->clears q->clears (Seq p q).
Proof.
 intros A B s r t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,s)) as [[v|] u] eqn:G.
 - injection E as R T;subst;exact (A _ _ _ G).
 - exact (Erode.trans _ _ _ (A _ _ _ G) (B _ _ _ E)).
Qed.
Lemma invalid : clears (routine guestFn_node_invalidate).
Proof.
 cbn [routine guestFn_node_invalidate body]. do 3 (apply seq;[apply write|]).
 intros s r t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 injection E as R T;subst;exact (Erode.id s).
Qed.
Lemma invalidate xs s t : proper s ->
 evaluate (Call (Some (None,None)) (strlit "node_invalidate") xs,s)=(None,t) ->
 Erode.link s t.
Proof.
 intros C E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|discriminate E].
 rewrite (proj1 C) in E. destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|discriminate E].
 unfold lookup_code in L;rewrite code_node_invalidate in L.
 cbn [binding guestFn_node_invalidate] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as Q U V;subst q.
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (_, _)) as [[[| | | |v| | ]|] u] eqn:F;try discriminate E.
 destruct (negb _);[discriminate E|]. injection E as E;subst t.
 exact (invalid (set_locals loc (dec_clock s)) _ _ F).
Qed.
