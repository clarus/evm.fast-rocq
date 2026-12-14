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
From Candidate.Round Require Import Mapped WordData Access Iteration Carried.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Definition update (xs:list varname) s t := forall x,
 Frame.same x s t \/ (In x xs /\ exists w,has x w t).
Lemma id xs s : update xs s s.
Proof. intros x;left;reflexivity. Qed.
Lemma join xs s t u : update xs s t -> update xs t u -> update xs s u.
Proof.
 intros A B x. destruct (B x) as [Y|Y];[|right;assumption].
 destruct (A x) as [Z|[Z [w W]]].
 - left;exact (eq_trans Y Z).
 - right;split;[exact Z|exists w;unfold has;rewrite Y;exact W].
Qed.
Definition moves xs p := forall s r t,evaluate (p,s)=(r,t) -> stays r -> update xs s t.
Lemma seq xs p q : moves xs p -> moves xs q -> moves xs (Seq p q).
Proof.
 intros A B s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[z|] u] eqn:F.
 - injection E as R T;subst;exact (A _ _ _ F H).
 - exact (join _ _ _ _ (A _ _ _ F I) (B _ _ _ E H)).
Qed.
Lemma choose xs e p q : moves xs p -> moves xs q -> moves xs (If e p q).
Proof.
 intros A B s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (drop_error E).
 destruct (negb _);[exact (A _ _ _ E H)|exact (B _ _ _ E H)].
Qed.
Lemma assign xs x e : In x xs -> Access.scalar e -> moves xs (Assign Local x e).
Proof.
 intros A B s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|] eqn:V;[|drop_error E].
 destruct (is_valid_value _ _ _ _);[|drop_error E]. injection E as R T;subst.
 destruct (B _ _ V) as [w ->]. intros y. destruct (decide (x=y)) as [->|D].
 - right;split;[exact A|exists w;apply WordData.local].
 - left;apply Carried.other;exact D.
Qed.
Lemma finish xs s t u x a : update xs (set_var x a (set_locals (locals s) u)) t ->
 update xs s (set_locals (res_var (locals t) (x,FLOOKUP (locals s) x)) t).
Proof.
 intros A y. destruct (decide (x=y)) as [->|D].
 - left;unfold Frame.same;cbn [locals set_locals]. rewrite FLOOKUP_pan_res_var_thm.
   destruct (decide _);congruence.
 - pose proof (Carried.restored y x s t (not_eq_sym D)) as R.
   destruct (A y) as [F|[F [w W]]].
   + left;exact (eq_trans R (eq_trans F (Carried.other _ _ _ _ D))).
   + right;split;[exact F|exists w;apply after_scope;assumption].
Qed.
Lemma dec xs x sh e p : moves xs p -> moves xs (Dec x sh e p).
Proof.
 intros A s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|drop_error E]. destruct (bool_decide _);[|drop_error E].
 destruct (evaluate (p,_)) as [z u] eqn:F. injection E as Z U;subst z t.
 exact (finish xs s u s x v (A _ _ _ F H)).
Qed.
Lemma after xs x sh f args p : moves xs p -> moves xs (DecCall x sh f args p).
Proof.
 intros A s r t E H. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [vs|]; [|drop_error E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|]; [|drop_error E].
 destruct (clock s =? 0); [drop_error E|].
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |v|id v| ]|] m] eqn:G;try drop_error E.
 destruct (_ && _)%bool;[|drop_error E].
 destruct (evaluate (p,_)) as [z u] eqn:F. injection E as Z U;subst z t.
 exact (finish xs s u m x v (A _ _ _ F H)).
Qed.
Lemma simple xs p : (forall x,preserves x p=true) -> moves xs p.
Proof. intros A s r t E H x;left;exact (preserves_ok _ _ (A x) _ _ _ E H). Qed.
Lemma stop xs e : moves xs (panLang.Return e).
Proof.
 intros s r t E H;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);[destruct (_<=?32)|];drop_error E.
Qed.
Ltac solve_moves :=
 first [apply simple;intros;reflexivity|apply stop|
 lazymatch goal with
 | |- moves _ (Seq _ _) => apply seq;solve_moves
 | |- moves _ (Dec _ _ _ _) => apply dec;solve_moves
 | |- moves _ (DecCall _ _ _ _ _) => apply after;solve_moves
 | |- moves _ (If _ _ _) => apply choose;solve_moves
 | |- moves _ (Assign Local _ _) => apply assign;[cbn;auto|first [apply scalar_load|intros s v;apply operator]]
 end].
