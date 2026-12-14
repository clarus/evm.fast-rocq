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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow SavedLists RecordIO ReadOnly FiniteWalk Projected Echo Falls Octets Meter Scoped MoreCode BlockCode InsertCode TrieCost Erode Orbit InsertState DeletePrice.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Implicit Types (m n:Mem) (w z a b:word 64).
Import WordData.
Definition step := match routine guestFn__mpt_insert_node with
 |Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ p) _)))=>p|_=>Skip end.
Definition outside (xs:list varname) p := forall x,~In x xs->Carried.keeps x p.
Lemma local xs y sh e p : outside (y::xs) p->outside xs (Dec y sh e p).
Proof.
 intros M x H. destruct (decide (x=y)) as [->|D].
 - intros s t E. exact (Frame.declared y y sh e p ltac:(tauto) s _ t E Logic.I).
 - apply Carried.declared;[congruence|apply M;cbn;intuition congruence].
Qed.
Lemma after xs y sh f args p : outside (y::xs) p->outside xs (DecCall y sh f args p).
Proof.
 intros M x H. destruct (decide (x=y)) as [->|D].
 - intros s t E. destruct (Carried.action _ _ _ _ _ _ _ E) as (a&u&v&->&_).
   unfold Frame.same;cbn [Contract.restore locals set_locals]. rewrite FLOOKUP_pan_res_var_thm.
   destruct (decide _);congruence.
 - apply Carried.called;[congruence|apply M;cbn;intuition congruence].
Qed.
Lemma store xs e f : outside xs (Store e f).
Proof.
 intros x D s t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|],(eval s f) as [v|];try discriminate E.
 destruct (mem_stores _ _ _ _) as [m|];[injection E as T;subst;reflexivity|discriminate E].
Qed.
Lemma branch xs e p q : outside xs p->outside xs q->outside xs (If e p q).
Proof.
 intros M N x H s t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try discriminate E.
 destruct (negb _);[apply M|apply N];assumption.
Qed.
Lemma seq xs p q : outside xs p ->outside xs q->outside xs (Seq p q).
Proof. intros M N x H;apply Carried.seq;auto. Qed.
Lemma call xs y f args : In y xs->outside xs (Carried.written y f args).
Proof. intros Y x H;apply local_keep;intro E;subst;contradiction. Qed.
Lemma assign xs y e : In y xs -> outside xs (Assign Local y e).
Proof.
 intros Y x H. apply Carried.base. cbn [preserves].
 destruct (decide _) as [->|];[contradiction|reflexivity].
Qed.
Lemma keep xs p : (forall x,preserves x p=true)->outside xs p.
Proof. intros A x _;apply Carried.base,A. Qed.
Ltac derive :=
 first [apply store|apply call;cbn;auto 15|apply assign;cbn;auto 15|apply keep;intros;reflexivity|
 apply local;derive|apply after;derive|apply seq;derive|apply branch;derive].
Lemma protected : outside [go;out;slot;node;level] step.
Proof.
 cbn [step routine guestFn__mpt_insert_node body]. unfold go,out,slot,node,level. derive.
Qed.
Lemma steady s t : evaluate (step,s)=(None,t) -> frame s t.
Proof.
 intros E x [A [B [C [D F]]]]. apply protected;[cbn;intuition congruence|exact E].
Qed.
Lemma normal : Falls.plain step.
Proof. cbn [step routine guestFn__mpt_insert_node body]. DeletePrice.plain. Qed.
