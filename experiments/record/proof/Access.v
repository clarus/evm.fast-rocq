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
From Candidate.Round Require Import Mapped Affine.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (e x y:exp 64).
Definition needs e x :=
 forall s, proper s -> forall v, eval s e=Some v -> reads s x.
Definition scalar e :=
 forall s v, eval s e=Some v -> exists w,v=ValWord w.
Lemma load s x v : eval s (panLang.Load One x)=Some v ->
 exists w, eval s x=Some (ValWord w) /\ memaddrs s w /\ v=Val (memory s w).
Proof.
 cbn [eval]. destruct (eval s x) as [[[w]| | ]|];try discriminate.
 cbn [mem_load mem_load_f]. destruct (classical_dec _);[|discriminate].
 intro E;injection E as E;subst v. exists w;auto.
Qed.
Lemma word_read x : needs (panLang.Load One x) x.
Proof.
 intros s H v E. destruct (load _ _ _ E) as (w&A&B&_).
 exists w. split;[exact A|exact (word_mapped _ _ H B)].
Qed.
Lemma scalar_load x : scalar (panLang.Load One x).
Proof.
 intros s v E. destruct (load _ _ _ E) as (w&_&_&->).
 destruct (memory s w). eexists;reflexivity.
Qed.
Lemma scalar_const a : scalar (panLang.Const a).
Proof. intros s v E;injection E as E;subst v;eexists;reflexivity. Qed.
Lemma byte_read x : needs (LoadByte x) x.
Proof.
 intros s H v E. cbn [eval] in E. destruct (eval s x) as [[[w]| | ]|] eqn:A;try discriminate E.
 unfold mem_load_byte in E. destruct (memory s _), (classical_dec _) as [C|]; [|discriminate E].
 exists w. split;[exact A|exact (byte_mapped _ _ H C)].
Qed.
Lemma byte_write x y : touch (StoreByte x y) x.
Proof.
 intros s H r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s x) as [[[w]| | ]|] eqn:A, (eval s y) as [[[v]| | ]|];try (inversion E;subst;contradiction).
 unfold mem_store_byte in E. destruct (memory s _), (classical_dec _) as [C|]; [|inversion E;subst;contradiction].
 exists w. split;[exact A|exact (byte_mapped _ _ H C)].
Qed.
Lemma word_write x y : scalar y -> touch (Store x y) x.
Proof.
 intros S s H r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s x) as [[[w]| | ]|] eqn:A, (eval s y) as [v|] eqn:B;
 try (inversion E;subst;contradiction).
 destruct (S _ _ B) as (b&->).
 cbn [flatten ValWord mem_stores mem_store] in E.
 unfold mem_store in E.
 destruct (classical_dec _) as [C|];[|inversion E;subst;contradiction].
 exists w. split;[exact A|exact (word_mapped _ _ H C)].
Qed.
Lemma prefix p q x : touch p x -> touch (Seq p q) x.
Proof.
 intros T s C r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[v|] u] eqn:G.
 - injection E as E X;subst. eapply T;eassumption.
 - exact (T s C _ _ G I).
Qed.
Lemma test_read e p q x : needs e x -> touch (If e p q) x.
Proof.
 intros A s C r t E R. rewrite evaluate_unfold in E; cbn [evaluate_body] in E.
 destruct (eval s e) as [v|] eqn:G;[exact (A _ C _ G)|inversion E;subst;contradiction].
Qed.
Lemma cmp_left c e x y : needs e x -> needs (Cmp c e y) x.
Proof.
 intros H s C v E. cbn [eval] in E.
 destruct (eval s e) eqn:G;[exact (H _ C _ G)|discriminate E].
Qed.
Lemma cmp_right c e x y : needs e x -> needs (Cmp c y e) x.
Proof.
 intros H s C v E. cbn [eval] in E.
 destruct (eval s e) eqn:G;[exact (H _ C _ G)|].
 destruct (eval s y) as [[[w]| | ]|];discriminate E.
Qed.
Lemma declare_read v sh e p x : needs e x -> touch (Dec v sh e p) x.
Proof.
 intros A s C r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [w|] eqn:G;[exact (A _ C _ G)|inversion E;subst;contradiction].
Qed.
Lemma call_read k f x y args : needs x y -> touch (Call k f (x::args)) y.
Proof.
 intros A s C r t E R. rewrite evaluate_unfold in E; cbn [evaluate_body OPT_MMAP] in E.
 destruct (eval s x) as [w|] eqn:G;[exact (A _ C _ G)|inversion E;subst;contradiction].
Qed.
Lemma dec_call_read v sh f x y args p : needs x y -> touch (DecCall v sh f (x::args) p) y.
Proof.
 intros A s C r t E R. rewrite evaluate_unfold in E; cbn [evaluate_body OPT_MMAP] in E.
 destruct (eval s x) as [w|] eqn:G;[exact (A _ C _ G)|inversion E;subst;contradiction].
Qed.
