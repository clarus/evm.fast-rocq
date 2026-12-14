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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode.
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
Import FrameFields WordData.
Implicit Types (e:exp 64) (i j k:N).

Definition outside s := Echo.erase (set_locals FEMPTY s).
Lemma whole s t : outside t=outside s->locals t=locals s->Echo.erase t=Echo.erase s.
Proof. intros A B. replace (Echo.erase t) with (set_locals (locals t) (outside t)) by reflexivity.
 rewrite A,B;reflexivity. Qed.
Lemma memory_eq s t : outside t=outside s->memory t=memory s.
Proof. intros H. exact (f_equal memory H). Qed.
Lemma closed (x:varname) s v0 u : locals u=locals (set_var x v0 s)->locals (restore x s u)=locals s.
Proof.
 intros E. apply fmap_ext. intro y. cbn [restore set_locals locals].
 rewrite FLOOKUP_pan_res_var_thm,E. cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE.
 repeat destruct (decide _);congruence.
Qed.
Lemma no_echo e p s t : live (While e p) s->enabled e s->
 evaluate (p,dec_clock s)=(None,t) -> Echo.erase t<>Echo.erase s.
Proof.
 intros L (w&W&T&K) E R.
 destruct (exact_run _ _ L) as (z&u&H&_&J). pose proof H as B.
 rewrite evaluate_unfold in H;cbn [evaluate_body] in H. rewrite W,T,K,fix_clock_evaluate,E in H.
 pose proof (evaluate_clock _ _ _ _ E) as C.
 cbn [dec_clock set_clock clock] in C. apply N.eqb_neq in K.
 pose proof (evaluate_add_clock_eq _ _ _ _ (clock s-clock t) (conj H J)) as G.
 rewrite <- (Echo.remove _ t),R,Echo.remove in G.
 replace (clock t+(clock s-clock t)) with (clock s) in G by lia.
 replace (set_clock (clock s) s) with s in G by (destruct s;reflexivity).
 rewrite B in G. pose proof (f_equal (fun v0=>clock (snd v0)) G) as D.
 cbn [snd clock set_clock] in D. lia.
Qed.
Definition still p := forall s r t,run p s r t ->outside t=outside s.
Lemma seq p q : still p -> still q -> still (Seq p q).
Proof.
 intros P Q s r t E. destruct (Unpack.separate _ _ _ _ _ E) as [[W A]|(u&A&B)].
 - exact (P _ _ _ A).
 - rewrite (Q _ _ _ B);exact (P _ _ _ A).
Qed.
Lemma local key sh e p : still p->still (Dec key sh e p).
Proof.
 intros H s r t E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&A&->).
 exact (H _ _ _ A).
Qed.
Lemma choose e p q : still p->still q->still (If e p q).
Proof.
 intros P Q s r t [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try solve [reject E].
 destruct (negb _);[exact (P _ _ _ (conj E H))|exact (Q _ _ _ (conj E H))].
Qed.

Lemma loop e p : still p->still (While e p).
Proof.
 intros M s. remember (clock s) as k eqn:J;revert s J.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J r t [E H]. pose proof E as F. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:W;try solve [reject E].
 destruct (negb _) eqn:T;[|injection E as U V;subst;reflexivity].
 destruct (clock s=?0) eqn:S0;[reject E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:D.
 assert (S1:enabled e s) by (exists w;auto).
 pose proof (M _ _ _ (conj D (body_ok _ _ _ _ _ _ _ F H S1 D))) as B.
 change (outside u=outside s) in B.
 pose proof (evaluate_clock _ _ _ _ D). cbn [clock dec_clock set_clock] in H0.
 apply N.eqb_neq in S0. destruct z as [[]|];try (injection E as U V;subst;exact B);
 rewrite <- B; exact (IH (clock u) ltac:(lia) u eq_refl r t (conj E H)).
Qed.
Fixpoint silent p := match p with
 | Skip|Assign Local _ _|panLang.Return _|Break|Continue=>true
 | Seq l q|If _ l q=>(silent l && silent q)%bool
 | Dec _ _ _ q|While _ q=>silent q
 | _=>false end.
Lemma test p : silent p=true->still p.
Proof.
 revert p. fix IH 1. intros p A.
 destruct p as [| |k | | | | | | | | | | | | | | | | | |];try destruct k;try discriminate A.
 all: cbn [silent] in A;try apply Bool.andb_true_iff in A as [L R].
 all: try solve [apply local,IH,A|apply seq;apply IH;assumption|apply choose;apply IH;assumption|apply loop,IH,A].
 all: intros s r t [E H];rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
 repeat match type of E with context[match ?z with _=>_ end]=>destruct z end;
 injection E as U V;subst;reflexivity.
Qed.
Lemma invoke f fn : FLOOKUP installed f=binding fn->silent (routine fn)=true->
 forall s args r t,from s f args r t->outside t=outside s.
Proof.
 intros B H s args r t (p&l&ret0&L&E&_).
 unfold lookup_code in L;rewrite B in L. destruct fn;try discriminate L.
 unfold binding in L;destruct (_ && _)%bool;[|discriminate L].
 injection L as U V W;subst p. exact (test _ H _ _ _ E).
Qed.
Lemma find s args r t : from s (strlit "htab_find_leaf") args r t ->outside t=outside s.
Proof. exact (invoke _ _ code_htab_find_leaf eq_refl _ _ _ _). Qed.
Lemma compare s args r t : from s (strlit "memeq") args r t ->outside t=outside s.
Proof. exact (invoke _ _ code_memeq eq_refl _ _ _ _). Qed.
