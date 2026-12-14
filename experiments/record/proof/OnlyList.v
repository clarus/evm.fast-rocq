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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration Guards Affine Access RlpRead HeaderReturn Catch MoreCode CheckCode Static SliceScan Branches.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition tagged (v0:v 64) := exists xs,v0=panSem.RStruct (V (W 1)::xs).
Definition lists p := forall s a t, evaluate (p,s)=(Some (panSem.Return a),t) -> tagged a.
Definition noseed p := forall s a t, evaluate (p,s)<>(Some (panSem.Return a),t).
Lemma skip : noseed Skip.
Proof. intros s a t;rewrite evaluate_unfold;discriminate. Qed.
Lemma call f xs : noseed (Call (Some (None,None)) f xs).
Proof.
 intros s a t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _);[|discriminate E]. destruct (lookup_code _ _ _) as [[q [loc ret]]|];[|discriminate E].
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |v| | ]|] u];try discriminate E.
 destruct (negb _);discriminate E.
Qed.
Lemma no_test e p q : noseed p -> noseed q -> noseed (If e p q).
Proof.
 intros A B s a t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try discriminate E.
 destruct (negb _);[exact (A _ _ _ E)|exact (B _ _ _ E)].
Qed.
Lemma first p q : lists q -> noseed p -> lists (Seq p q).
Proof.
 intros B A s a t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[v|] u] eqn:G.
 - injection E as R T;subst;exfalso;exact (A _ _ _ G).
 - exact (B _ _ _ E).
Qed.
Lemma both e p q : lists p -> lists q -> lists (Seq (If e p Skip) q).
Proof.
 intros A B s a t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try discriminate E.
 destruct (negb _).
 - destruct (evaluate (p,s)) as [[v|] u] eqn:G.
   + injection E as R T;subst. exact (A _ _ _ G).
   + exact (B _ _ _ E).
 - rewrite evaluate_unfold in E;cbn [evaluate_body] in E. exact (B _ _ _ E).
Qed.
Lemma declared x sh e p : lists p -> lists (Dec x sh e p).
Proof.
 intros A s a t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);[|discriminate E]. destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r u] eqn:G;injection E as R T;subst. exact (A _ _ _ G).
Qed.
Lemma called x sh f xs p : lists p -> lists (DecCall x sh f xs p).
Proof.
 intros A s a t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _);[|discriminate E]. destruct (lookup_code _ _ _) as [[q [loc ret]]|];[|discriminate E].
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |v| | ]|] u];try discriminate E.
 destruct (_ && _)%bool;[|discriminate E].
 destruct (evaluate (p,_)) as [r y] eqn:G;injection E as R T;subst. exact (A _ _ _ G).
Qed.
Lemma head xs : lists (panLang.Return (panLang.RStruct (lit 1::xs))).
Proof.
 intros s a t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 cbn [eval OPT_MMAP lit] in E. destruct (OPT_MMAP (eval s) xs) as [ys|];[|discriminate E].
 cbn [option.OPTION_BIND] in E. destruct (_<=?_) in E;[|discriminate E]. injection E as R T;subst a. exists ys;reflexivity.
Qed.
Ltac tagged_only :=
 first [apply head | apply declared;tagged_only | apply called;tagged_only |
 apply first;[tagged_only|first [apply call|apply no_test;[apply call|apply skip]] ]|
 apply both;tagged_only].
Definition final := match routine guestFn_rlp_item with
 | Seq _ (Dec _ _ _ (Seq _ (Seq _ (Seq _ p))))=>p | _=>Skip end.
Lemma end_list : lists final.
Proof. cbn [final routine guestFn_rlp_item body];tagged_only. Qed.
