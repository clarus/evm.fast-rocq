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
From Candidate.Round Require Import Mapped Carried.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Local Open Scope N_scope.
Implicit Types (a b c d w z:word 64).
Definition plain p := forall s r t,evaluate (p,s)=(r,t) -> Motion.returns r -> r=None.
Lemma dec x sh f xs p : plain p -> plain (DecCall x sh f xs p).
Proof.
 intros A s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [vs|]; [|drop_error E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|]; [|drop_error E].
 destruct (clock s =? 0); [drop_error E|].
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |v|id v| ]|] m] eqn:G;try drop_error E.
 destruct (_ && _)%bool;[|drop_error E].
 destruct (evaluate (p,_)) as [z u] eqn:F. injection E as Z U;subst z t.
 exact (A _ _ _ F H).
Qed.
Lemma after x f xs : plain (written x f xs).
Proof.
 intros s r t E H. unfold written in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [vs|]; [|drop_error E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|]; [|drop_error E].
 destruct (clock s =? 0); [drop_error E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |v|id v| ]|] m] eqn:G;try drop_error E.
 destruct (negb _);[drop_error E|]. destruct (is_valid_value _ _ _ _);[|drop_error E].
 injection E as R T;subst;reflexivity.
Qed.
Lemma assign x e : plain (Assign Local x e).
Proof.
 intros s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);[|drop_error E]. destruct (is_valid_value _ _ _ _);[|drop_error E].
 injection E as R T;subst;reflexivity.
Qed.
Lemma seq p q : plain p -> plain q -> plain (Seq p q).
Proof.
 intros A B s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[z|] u] eqn:F.
 - injection E as R T;subst;exact (A _ _ _ F H).
 - exact (B _ _ _ E H).
Qed.
Lemma loop e p : plain (While e p).
Proof.
 intros s r t E H. remember (clock s) as k eqn:J;revert s J E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (drop_error E).
 destruct (negb _);[|injection E as R T;subst;reflexivity].
 destruct (clock s=?0) eqn:B;[drop_error E|].
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:F.
 pose proof (evaluate_clock _ _ _ _ F) as D. cbn [clock dec_clock set_clock] in D. apply N.eqb_neq in B.
 destruct z as [[]|];try (drop_error E);try (injection E as R T;subst;reflexivity);
 exact (IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Lemma choose e p q : plain p -> plain q -> plain (If e p q).
Proof.
 intros A B s r t E H;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try drop_error E.
 destruct (negb _);[exact (A _ _ _ E H)|exact (B _ _ _ E H)].
Qed.
Lemma stop e : plain (panLang.Return e).
Proof.
 intros s r t E H;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);[destruct (_<=?32)|];drop_error E.
Qed.
Lemma skip : plain Skip.
Proof. intros s r t E H;rewrite evaluate_unfold in E;injection E as R T;subst;reflexivity. Qed.
Lemma other x f xs y : x<>y -> Carried.keeps y (written x f xs).
Proof. apply Carried.local_keep. Qed.
Ltac derive := first [apply assign|apply after|apply loop|apply stop|apply skip|
 apply dec;derive|apply seq;derive|apply choose;derive].
