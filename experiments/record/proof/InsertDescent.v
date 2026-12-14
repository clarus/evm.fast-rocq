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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow SavedLists RecordIO ReadOnly FiniteWalk Projected Echo Falls Octets Meter Scoped MoreCode BlockCode InsertCode TrieCost Erode Orbit InsertState DeletePrice InsertLocal InsertMemory InsertWork.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Implicit Types (m n:Mem) (w z a b:word 64).
Import WordData.
Definition descend addr inc :=
 Seq (Assign Local rName (ref node))
 (Seq (Assign Local nn (panLang.Load One addr))
 (Seq (Assign Local ns addr)
 (Seq (Assign Local nl inc) (Assign Local go (lit 1))))).
Lemma value s t x e : evaluate (Assign Local x e,s)=(None,t) ->
 exists v,eval s e=Some v /\ t=set_var x v s.
Proof.
 intros E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|] eqn:J;[|discriminate E].
 destruct (is_valid_value _ _ _ _);[injection E as T;subst;exists v;auto|discriminate E].
Qed.
Definition stable e := forall s v,eval (set_var nn v s) e=eval s e.
Lemma down addr inc : stable addr->Access.scalar inc->work (descend addr inc).
Proof.
 intros S A s t w C D H E. unfold descend in E.
 destruct (AtZero.join _ _ _ _ E) as [s0 [F0 G0]].
 pose proof (assigned _ _ _ _ _ (WordData.var _ _ _ H) F0) as B0;subst s0.
 destruct (AtZero.join _ _ _ _ G0) as [s1 [F1 G1]].
 destruct (value _ _ _ _ F1) as (v&L&->).
 destruct (Access.load _ _ _ L) as (a&J&_&->).
 remember (memory (set_var rName (V w) s) a) as z eqn:Z. destruct z as [b].
 destruct (AtZero.join _ _ _ _ G1) as [s2 [F2 G2]].
 assert (J2:gives (set_var nn (Val (Word b)) (set_var rName (V w) s)) addr a)
 by (unfold gives;rewrite S;exact J).
 pose proof (assigned _ _ _ _ _ J2 F2) as B2;subst s2.
 destruct (AtZero.join _ _ _ _ G2) as [s3 [F3 G3]].
 destruct (value _ _ _ _ F3) as (v&U&->).
 destruct (A _ _ U) as [c ->].
 pose proof (assigned _ _ _ _ _ (lit_ok _ 1) G3) as B3;subst t.
 right. split;[exact (Erode.id s)|]. unfold next_values.
 split;[apply WordData.local|]. split;[do 4 (apply fresh_scope;[discriminate|]);apply WordData.local|].
 exists a,b,c. repeat split;try solve [repeat (apply fresh_scope;[discriminate|]);apply WordData.local].
 symmetry;exact Z.
Qed.
Lemma extension : stable (Op asm.Add [ref node;lit 48]).
Proof.
 intros s v. cbn [eval OPT_MMAP ref set_var set_locals locals lookup_kvar].
 repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma branch : stable (Op asm.Add [ref node;lit 32;Panop Mul [ref (strlit "idx");lit 8]]).
Proof.
 intros s v. cbn [eval OPT_MMAP ref set_var set_locals locals lookup_kvar].
 repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
