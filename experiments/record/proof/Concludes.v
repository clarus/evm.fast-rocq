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
Definition ends p := forall s r t,evaluate (p,s)=(r,t) -> stays r -> r=None.
Lemma dec x sh f xs p : ends p -> ends (DecCall x sh f xs p).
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
Lemma after x f xs : ends (written x f xs).
Proof.
 intros s r t E H. unfold written in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [vs|]; [|drop_error E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|]; [|drop_error E].
 destruct (clock s =? 0); [drop_error E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |v|id v| ]|] m] eqn:G;try drop_error E.
 destruct (negb _);[drop_error E|]. destruct (is_valid_value _ _ _ _);[|drop_error E].
 injection E as R T;subst;reflexivity.
Qed.
Lemma assign x e : ends (Assign Local x e).
Proof.
 intros s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);[|drop_error E]. destruct (is_valid_value _ _ _ _);[|drop_error E].
 injection E as R T;subst;reflexivity.
Qed.
Lemma seq p q : ends p -> ends q -> ends (Seq p q).
Proof.
 intros A B s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[z|] u] eqn:F.
 - injection E as R T;subst;exact (A _ _ _ F H).
 - exact (B _ _ _ E H).
Qed.
Lemma written_value x e s t v : eval s e=Some v -> evaluate (Assign Local x e,s)=(None,t) ->
 t=set_var x v s.
Proof.
 intros G E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;rewrite G in E.
 destruct (is_valid_value _ _ _ _);[injection E as T;subst;reflexivity|discriminate E].
Qed.
Ltac derive := first [apply assign|apply after|apply dec;derive|apply seq;derive].
