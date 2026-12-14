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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow SavedLists RecordIO ReadOnly FiniteWalk Projected Echo Falls Octets Meter Scoped MoreCode BlockCode InsertCode TrieCost Erode Orbit InsertState DeletePrice InsertLocal InsertMemory InsertWork InsertDescent InsertChoice InsertStore.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Implicit Types (m n:Mem) (w z a b:word 64).
Import WordData.
Definition untouched x := x<>go /\ x<>out /\ x<>slot /\ x<>node /\ x<>level.
Lemma create x v s : x<>out->x<>slot->x<>node->start s->start (set_var x v s).
Proof.
 intros O S N [H [d D]]. split;[|exists d;apply fresh_scope;assumption].
 intros a b A B. unfold has in A,B;rewrite (Carried.other _ _ v s S) in A;rewrite (Carried.other _ _ v s N) in B.
 exact (H _ _ A B).
Qed.
Lemma project x s t : untouched x->start t->InsertState.ready t->
 start (Contract.restore x s t) /\ InsertState.ready (Contract.restore x s t).
Proof.
 intros [G [O [S [N L]]]] [H [d D]] [J (a&b&c&e&A&B&C&E)].
 split.
 - split;[|exists d;apply after_scope;assumption].
   intros y z Y Z. unfold has in Y,Z.
   rewrite (restored slot x s t (not_eq_sym S)) in Y.
   rewrite (restored node x s t (not_eq_sym N)) in Z. exact (H _ _ Y Z).
 - split;[apply after_scope;assumption|]. exists a,b,c,e;repeat split;apply after_scope;assumption.
Qed.
Definition certified p:=forall s t,proper s->start s->evaluate (p,s)=(None,t)->
 dead t \/ start t /\ InsertState.ready t /\ Erode.link s t.
Lemma dec x sh e p : untouched x->certified p->certified (Dec x sh e p).
Proof.
 intros H F s t C S E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|discriminate E]. destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r u] eqn:K. injection E as U V;subst r t.
 destruct H as [G [O [T [N L]]]].
 destruct (F (set_var x v s) _ C (create x v s O T N S) K) as [A|[A [B M]]].
 - left;apply after_scope;assumption.
 - destruct (project x s u ltac:(unfold untouched;auto 7) A B) as [J X].
   right;split;[exact J|split;[exact X|exact M]].
Qed.
Lemma quiet : Carried.keeps go (Seq flush swap).
Proof.
 apply InsertLocal.seq with (xs:=[out;node;slot;level]);try (cbn;intuition discriminate).
 - unfold flush,out;InsertLocal.derive.
 - unfold swap,node,slot,level;InsertLocal.derive.
Qed.
Lemma core : certified (Seq (Assign Local go (lit 0)) (Seq choice (Seq flush swap))).
Proof.
 intros s t C S E. destruct (AtZero.join _ _ _ _ E) as [s0 [F H]].
 pose proof (assigned _ _ _ _ _ (lit_ok s 0) F) as ->.
 destruct (AtZero.join _ _ _ _ H) as [u [J K]].
 destruct (pending (set_var go (V (W 0)) s) _ C (WordData.local s go (W 0)) J) as [D|[M [O [A (w&X&Y&Z)]]]].
 - left;unfold dead,has;rewrite (quiet _ _ K);exact D.
 - destruct (AtZero.join _ _ _ _ K) as [v [P Q]].
   right. exact (swap_ok _ _ _ (resume _ _ _ _ (create go (V (W 0)) s ltac:(discriminate)
   ltac:(discriminate) ltac:(discriminate) S) M O A X Y Z P) Q).
Qed.
Lemma complete : certified InsertLocal.step.
Proof.
 cbn [InsertLocal.step routine guestFn__mpt_insert_node body].
 do 4 (apply dec;[unfold untouched;repeat split;discriminate|]). exact core.
Qed.
Lemma advance s t: proper s->start s->turn (Octets.nz go) InsertLocal.step s t ->
 dead t \/ (start t /\ InsertState.ready t /\ track s t).
Proof.
 intros C S [_ (r&E&R)].
 assert (U:r=None) by (apply (InsertLocal.normal _ _ _ E);destruct r as [[]|];try contradiction;exact Logic.I).
 subst r. destruct (complete (dec_clock s) t C S E) as [D|[A [B M]]];[auto|].
 right;split;[exact A|split;[exact B|split;[exact M|exact (steady _ _ E)]]].
Qed.
