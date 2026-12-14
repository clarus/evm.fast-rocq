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
From Candidate.Round Require Import Mapped Charge Progress WordData Contract Invoke Carried AtZero JumpStep MergeMove Meter Scoped Walks HeaderRange MergeInner MergeClip MergePath EmptyMerge.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition merge_pass p q r finish :=
 Dec leftName One (lit 0) (Seq (While inside (merge (core p q r))) finish).
Definition positive n := word_cmp Less (W 0) (W n)=true.
Lemma stuck step : motion unitUp width step=Some false -> motion unitUp lim step=Some false ->
 (forall s n,n<2^64 -> MergeClip.fields n 0 s->zero leftName s->completes step s) ->
 forall s n,n<2^64 -> positive n -> MergeClip.fields n 0 s->zero leftName s->
 fst (evaluate (While inside step,s))=Some panSem.TimeOut.
Proof.
 intros M A B s n L D H J. remember (clock s) as k eqn:F. revert s F H J.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s F H J.
 pose proof (WordData.compare s Less (ref leftName) (ref lim) _ _ J (proj1 H)) as Y.
 unfold positive in D;rewrite D in Y. unfold Contract.test in Y.
 rewrite evaluate_unfold;cbn [evaluate_body]. change (eval s inside) with (eval s (Cmp Less (ref leftName) (ref lim))).
 rewrite Y. change (if true then n2w 1 else n2w 0:word 64) with (W 1).
 cbn [ValWord]. change (negb (bool_decide (W 1=n2w 0))) with true. cbn beta iota.
 destruct (clock s=?0) eqn:Z;[reflexivity|]. rewrite fix_clock_evaluate.
 destruct (B (dec_clock s) n L H J) as (t&E&P). rewrite E.
 apply (IH (clock t));[|reflexivity| |assumption].
 - pose proof (evaluate_clock _ _ _ _ E) as O;cbn [dec_clock clock set_clock] in O. apply N.eqb_neq in Z;lia.
 - split;[exact (shrinks _ _ A (dec_clock s) _ _ (proj1 H) E)|exact (shrinks _ _ M (dec_clock s) _ _ (proj2 H) E)].
Qed.
Lemma no_pass p q r f :
 motion unitUp width (merge (core p q r))=Some false ->
 motion unitUp lim (merge (core p q r))=Some false ->
 forall s,enabled outside s -> zero width s ->
 fst (evaluate (merge_pass p q r f,dec_clock s))=Some panSem.TimeOut.
Proof.
 intros M N s G X. destruct (ReachGuard.test true _ _ _ G) as [a [b [A [B L]]]].
 change (has width a s) in A. change (has lim b s) in B.
 unfold zero,has in X;unfold has in A. rewrite X in A;injection A as A;subst a.
 assert (D:positive (w2n b)).
 { unfold positive;rewrite id_n. destruct G as (w&H&T&_).
   pose proof (WordData.compare s Less (ref width) (ref lim) (W 0) b X B) as K.
   unfold Contract.test in K. unfold outside,below in H;rewrite K in H.
   destruct (word_cmp _ _ _) eqn:J;[reflexivity|injection H as H;subst;discriminate T]. }
 set (t:=set_var leftName (V (W 0)) (dec_clock s)).
 assert (P:MergeClip.fields (w2n b) 0 t) by
  (apply fields_shift;[discriminate|discriminate|split;[rewrite id_n;exact B|exact X]]).
 assert (Z:zero leftName t) by apply WordData.local.
 pose proof (stuck _ M N (fun s n=>self s n p q r) _ _ (word_span b) D P Z) as Y.
 unfold merge_pass;rewrite evaluate_unfold;cbn [evaluate_body].
 change (eval (dec_clock s) (lit 0)) with (Some (V (W 0))).
 cbn beta iota. match goal with |- context[if ?x then _ else _] => destruct x eqn:U end.
 - change (fst (let '(z,u):= evaluate (Seq (While inside (merge (core p q r))) f,t) in
                 (z,restore leftName (dec_clock s) u)) = Some panSem.TimeOut).
   rewrite evaluate_unfold;cbn [evaluate_body];rewrite fix_clock_evaluate.
   destruct (evaluate (While _ _,t)) as [z u];cbn [fst] in Y;subst z;reflexivity.
 - unfold bool_decide in U. destruct (decide _) in U;[discriminate|exfalso;apply n;reflexivity].
Qed.
