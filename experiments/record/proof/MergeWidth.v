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
From Candidate.Round Require Import Mapped Charge Progress Affine WordData Contract Invoke Carried AtZero JumpStep MergeMove Meter Scoped Walks HeaderRange MergeInner MergeClip MergePath.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition next p := forall s r t w,has width w s->evaluate (p,s)=(r,t)->stays r->
 has width (word_mul w (W 2)) t.
Lemma double : next (Assign Local width (Panop Mul [ref width;lit 2])).
Proof.
 intros s r t w H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 assert (A:gives s (Panop Mul [ref width;lit 2]) (word_mul w (W 2))).
 { apply mul_eval;exists w;auto. }
 unfold gives in A. rewrite A in E. destruct (is_valid_value _ _ _ _);
 injection E as U V;subst;[apply WordData.local|contradiction].
Qed.
Lemma after p q : motion unitUp width p=Some false -> next q -> next (Seq p q).
Proof.
 intros M A s r t w H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E;destruct (evaluate (p,s)) as [[v|] u] eqn:F.
 - injection E as U V;subst r t. pose proof (proj1 (MotionProof.sound _ _ _ _ M _ _ _ _ H F
    ltac:(destruct v;try contradiction;exact I)));discriminate.
 - exact (A _ _ _ _ (shrinks _ _ M _ _ _ H F) E R).
Qed.
Lemma bind x sh e p : x<>width -> next p -> next (Dec x sh e p).
Proof.
 intros X A s r t w H E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|injection E as U V;subst;contradiction].
 destruct (bool_decide _);[|injection E as U V;subst;contradiction].
 destruct (evaluate (p,_)) as [z u] eqn:F;injection E as Z U;subst z t.
 apply (returned _ x s u _ (not_eq_sym X));exact (A _ _ _ _ (fresh_scope _ _ _ _ _ X H) F R).
Qed.
Ltac derive := first [apply double|apply after;[reflexivity|derive]|apply bind;[discriminate|derive]].
Definition active s := exists w,has width (W w) s /\ 0<w<=2^63.
Lemma passes p b : next p ->
 (forall s,enabled outside s -> has width (W 0) s ->
 fst (evaluate (p,dec_clock s))=Some panSem.TimeOut) ->
 scoped active p b ->
 forall n i,n+i=64 -> scoped (has width (W (2^i))) (While outside p) (n*(1+b)).
Proof.
 intros D Z B. induction n as [|n IH] using N.peano_ind.
 all: intros i J s r t C H E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
 destruct (eval s outside) as [[[z]| | ]|] eqn:T;try (injection E as _ U;subst t;lia);
 destruct (negb _) eqn:Y;[|injection E as _ U;subst t;lia];
 destruct (clock s=?0) eqn:U;[injection E as V _;subst r;contradiction|];
 rewrite fix_clock_evaluate in E;destruct (evaluate (p,dec_clock s)) as [y u] eqn:F;
 assert (K:y<>Some panSem.TimeOut) by (intro W0;subst;injection E as V _;subst;contradiction).
 - replace i with 64 in H by lia. change (has width (W 0) s) in H.
   specialize (Z s (ex_intro _ _ (conj T (conj Y U))) H);rewrite F in Z;contradiction.
 - assert (A:0<2^i<=2^63).
   { split;[apply N.neq_0_lt_0,N.pow_nonzero;lia|apply N.pow_le_mono_r;lia]. }
   specialize (B (dec_clock s) _ _ C (ex_intro _ (2^i) (conj H A)) F K).
   cbn [dec_clock clock set_clock] in B. rewrite N.mul_succ_l.
   assert (Q:stays y -> has width (W (2^N.succ i)) u).
   { intro P. unfold W;rewrite N.pow_succ_r', N.mul_comm, <-word_mul_n2w. exact (D (dec_clock s) _ _ _ H F P). }
   destruct y as [[]|];try (injection E as _ V;subst t;lia);
    specialize (IH (N.succ i) ltac:(lia) u _ _ (proper_end _ _ _ _ F C) (Q I) E R);lia.
Qed.
