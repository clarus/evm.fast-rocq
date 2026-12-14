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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow SavedLists RecordIO ReadOnly FiniteWalk Projected Echo Falls Octets Meter Scoped MoreCode BlockCode InsertCode TrieCost Erode Orbit InsertState DeletePrice InsertLocal InsertMemory InsertWork InsertDescent.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Implicit Types (m n:Mem) (w z a b:word 64).
Import WordData.
Definition choice := match InsertLocal.step with
 |Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq p _)))))=>p|_=>Skip end.
Definition nonempty := match choice with If _ _ p=>p|_=>Skip end.
Definition empty := match choice with If _ p _=>p|_=>Skip end.
Lemma result p : outside [rName] p->Carried.keeps go p.
Proof. intros M;apply M;cbn;intros [A|A];[discriminate|contradiction]. Qed.
Lemma keep : outside [rName;nn;ns;nl;go] choice.
Proof.
 cbn [choice InsertLocal.step routine guestFn__mpt_insert_node body]. unfold rName,nn,ns,nl,go.
 InsertLocal.derive.
Qed.
Lemma no_node : Carried.keeps go empty.
Proof. apply Carried.local_keep;discriminate. Qed.
Ltac terminal := apply InsertWork.stop;apply result;unfold rName;InsertLocal.derive.
Ltac decl := apply InsertWork.local;[unfold InsertWork.fresh;repeat split;discriminate|].
Ltac descend_to := apply down;[first [exact extension|exact InsertDescent.branch]|intros s v;apply operator].
Lemma active : work nonempty.
Proof.
 cbn [nonempty choice InsertLocal.step routine guestFn__mpt_insert_node body].
 decl.
 apply InsertWork.seq;[reflexivity|reflexivity| |].
 { intros s t C E. apply Erode.silent. eapply ReadOnly.branch;[ | |exact C|exact E]; [apply ReadOnly.notify;exact rejects|apply ReadOnly.atom;reflexivity]. }
 apply InsertWork.seq;[reflexivity|reflexivity|apply invalidate|].
 apply InsertWork.branch;[terminal|]. apply InsertWork.branch.
 - decl. decl. apply InsertWork.call;[unfold InsertWork.fresh;repeat split;discriminate|exact InsertMemory.prefix|].
   apply InsertWork.branch;[descend_to|terminal].
 - apply InsertWork.branch;[terminal|]. decl. descend_to.
Qed.
Lemma condition x p q s t :
 evaluate (If (Cmp Equal (ref x) (lit 0)) p q,s)=(None,t) ->
 (has x (W 0) s /\ evaluate (p,s)=(None,t)) \/
 (exists w,has x w s /\ w<>W 0 /\ evaluate (q,s)=(None,t)).
Proof.
 intros E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s (ref x)) as [[[w]| | ]|] eqn:H;
 try (cbn [eval] in E;rewrite H in E;discriminate E).
 pose proof (WordData.compare s Equal (ref x) (lit 0) w (W 0) H (lit_ok s 0)) as Q.
 unfold Contract.test in Q;rewrite Q in E.
 cbn [word_cmp] in E. unfold bool_decide in E. destruct (decide (w=W 0)) as [->|D].
 - left;split;[exact H|exact E].
 - right;exists w;split;[exact H|split;[exact D|exact E]].
Qed.
Lemma pending s t : proper s->dead s->evaluate (choice,s)=(None,t) ->
 dead t \/ (Erode.link s t /\ Frame.same out s t /\ Frame.same slot s t /\
   exists w,has node w s /\ w<>W 0 /\ next_values w t).
Proof.
 intros C D E. destruct (condition node empty nonempty _ _ E) as [[_ H]|(w&X&Y&F)].
 - left;unfold dead,has;rewrite (no_node _ _ H);exact D.
 - destruct (active _ _ _ C D X F) as [A|[A B]];[auto|]. right.
   split;[exact A|]. split;[apply keep;[cbn;intuition discriminate|exact E]|].
   split;[apply keep;[cbn;intuition discriminate|exact E]|]. exists w;auto.
Qed.
