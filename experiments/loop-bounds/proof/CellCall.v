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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
Import FrameFields Quartet Buffer ByteView WordData.
Implicit Types (i j k len high level low count:N) (big:bool).
Import Degree CellVars.
Import Degree CellVars WordData.

Definition assign key f xs := Call (Some (Some (Local,key),None)) f xs : prog 64.
Definition declared f sh := forall (vs:list (v 64)) p loc ret,
 lookup_code installed f vs=Some (p,(loc,ret))->ret=sh.
Lemma actual_result key f xs s r t sh : proper s->declared f sh ->run (assign key f xs) s r t->
 (exists v u,r=None /\ actual s f xs (Some (panSem.Return v)) u /\
    shape_of v=sh /\ t=Meter.later s key v u) \/
 (exists u,sent r /\ actual s f xs r u /\ t=empty_locals u).
Proof.
 intros C A [E H]. unfold assign in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:K;[|reject E].
 rewrite (proj1 C) in E. destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:L;[|reject E].
 destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
 fold (entry s loc) in E. destruct (evaluate (p,entry s loc)) as [z u] eqn:G.
 assert (Z:called z) by (destruct z as [[]|];try exact Logic.I;reject E).
 assert (B:actual s f xs z u).
 { exists args;split;[exact K|]. exists p,loc,ret;split;[exact L|].
   split;[split;[exact G|destruct z as [[]|];try contradiction;split;discriminate]|exact Z]. }
 destruct z as [[| | | |v|id v|ev]|];try contradiction.
 - destruct (negb _) eqn:T;[reject E|]. destruct (is_valid_value _ _ _ _);[|reject E].
   injection E as R U;subst r t. apply Bool.negb_false_iff in T;apply bool_decide_spec in T.
   left;exists v,u. split;[reflexivity|split;[exact B|split;[rewrite T;exact (A _ _ _ _ L)|reflexivity]]].
 - injection E as R U;subst;right;exists u;split;[exact Logic.I|auto].
 - injection E as R U;subst;right;exists u;split;[exact Logic.I|auto].
Qed.
Definition sub := strlit "fq_sub".
Definition mul := strlit "fq_mul".
Definition inv := strlit "fq_inv".
Definition sign := strlit "u256_is_zero".
Lemma sub_four : declared sub four.
Proof.
 intros vs p l ret0 L. unfold lookup_code,sub in L;rewrite code_fq_sub in L.
 cbn [Witness.binding guestFn_fq_sub] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U I R;subst;reflexivity.
Qed.
Lemma after key f xs args s r t sh :
 proper s->local_fn f->declared f sh ->OPT_MMAP (eval s) xs=Some args->
 run (assign key f xs) s r t ->
 r=None /\ proper t /\ memory t=memory s /\
 (exists v,LocalCall.value f args v /\ shape_of v=sh /\ locals t=locals (set_var key v s)).
Proof.
 intros C M A H E. pose proof (outcome_ok _ _ _ _ C E) as P.
 destruct (actual_result _ _ _ _ _ _ _ C A E) as [(v&u&->&B&T&->)|(u&R&B&_)];
 pose proof (Unpack.arguments _ _ _ _ _ _ B H) as G;
 destruct (LocalCall.returned _ _ _ _ _ M C G) as [[v1 X] Y].
 - split;[reflexivity|split;[exact P|split;[exact Y|exists v;split]]].
   + exists s,u;auto.
   + split;[exact T|reflexivity].
 - subst r;contradiction.
Qed.
Lemma pure_call key f sh xs q args s r t :
 proper s->local_fn f->OPT_MMAP (eval s) xs=Some args->
 run (DecCall key sh f xs q) s r t ->
 exists v u h,LocalCall.value f args v /\ shape_of v=sh /\ proper u /\ memory u=memory s /\
   be u=be s /\ run q (Meter.later s key v u) r h /\ t=restore key s h.
Proof.
 intros C M K E. destruct (Unpack.binding_run _ _ _ _ _ _ _ _ C E) as (u&z&A&Y).
 pose proof (Unpack.arguments _ _ _ _ _ _ A K) as G.
 destruct (LocalCall.returned _ _ _ _ _ M C G) as [[v ->] B].
 destruct Y as [(v1&h&F&T&H&->)|(R&_)];[|contradiction].
 injection F as <-. exists v,u,h. split;[exists s,u;auto|].
 split;[exact T|split;[exact (from_end _ _ _ _ _ C G)|split;[exact B|]]].
 split;[exact (endian _ _ _ _ _ G)|auto].
Qed.
