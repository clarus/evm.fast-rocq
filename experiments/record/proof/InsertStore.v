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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow SavedLists RecordIO ReadOnly FiniteWalk Projected Echo Falls Octets Meter Scoped MoreCode BlockCode InsertCode TrieCost Erode Orbit InsertState DeletePrice InsertLocal InsertMemory InsertWork InsertDescent InsertChoice.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Implicit Types (m n:Mem) (w z a b:word 64).
Import WordData.
Definition flush :=
 If (Cmp Equal (ref slot) (lit 0))
  (Assign Local out (ref rName)) (Store (ref slot) (ref rName)).
Definition restart s t := Erode.link s t /\ has go (W 1) t /\
 exists a b c d,has nn b t /\ has ns a t /\ has nl c t /\ has out d t /\
  (b<>W 0 -> memory t a=Word b).
Lemma writes s t a b : has slot a s->has rName b s->
 evaluate (Store (ref slot) (ref rName),s)=(None,t) -> t=RecordIO.written s a b.
Proof.
 intros S R E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 change (eval s (ref slot)=Some (V a)) in S.
 change (eval s (ref rName)=Some (V b)) in R.
 rewrite S,R in E;cbn [V ValWord flatten mem_stores] in E. unfold mem_store in E.
 destruct (classical_dec _);[injection E as T;subst;reflexivity|discriminate E].
Qed.
Lemma alias m n a b w z : Erode.below m n ->n z=Word w->m a=Word b->
 b<>W 0-> ((z =+ Word w) m) a=Word b.
Proof.
 intros M A B H. unfold UPDATE;destruct (decide _) as [X|];[|exact B].
 subst a. specialize (M z). unfold Erode.gone in M;intuition congruence.
Qed.
Lemma resume s u t w : start s-> Erode.link s u->Frame.same out s u->Frame.same slot s u->
 has node w s->w<>W 0->next_values w u->evaluate (flush,u)=(None,t)->restart s t.
Proof.
 intros [L [d D]] M O S H X [G [R (a&b&c&B&A&C&F)]] E.
 destruct (condition slot (Assign Local out (ref rName)) (Store (ref slot) (ref rName)) u t E)
  as [[_ P]|(z&Z&Y&Q)].
 - pose proof (assigned _ _ _ _ _ (WordData.var _ _ _ R) P) as T;subst t.
   split;[exact M|]. split;[apply fresh_scope;[discriminate|exact G]|].
   exists a,b,c,w;split;[apply fresh_scope;[discriminate|exact B]|].
   split;[apply fresh_scope;[discriminate|exact A]|].
   split;[apply fresh_scope;[discriminate|exact C]|]. split;[apply WordData.local|intros;exact F].
 - pose proof (writes _ _ _ _ Z R Q) as T;subst t.
   assert (U:memory s z=Word w) by (apply L;[unfold has;rewrite <- S;exact Z|exact H|exact Y|exact X]).
   split;[split;[exact (proj1 M)|exact (Erode.restore z w _ _ (proj2 M) U)]|].
   split;[exact G|]. exists a,b,c,d;split;[exact B|]. split;[exact A|].
   split;[exact C|]. split;[exact (eq_trans O D)|].
   exact (alias _ _ _ _ _ _ (proj2 M) U F).
Qed.
Definition swap :=
 Seq (Assign Local node (ref nn))
 (Seq (Assign Local slot (ref ns)) (Assign Local level (ref nl))).
Lemma equal x w z s : has x w s->has x z s->w=z.
Proof. unfold has,ValWord;congruence. Qed.
Lemma swap_ok s u t : restart s u->evaluate (swap,u)=(None,t)->
 start t /\ InsertState.ready t /\ Erode.link s t.
Proof.
 intros [M [G (a&b&c&d&B&A&C&D&F)]] E. unfold swap in E.
 destruct (AtZero.join _ _ _ _ E) as [s0 [X E0]].
 pose proof (assigned _ _ _ _ _ (WordData.var _ _ _ B) X) as T0;subst s0.
 destruct (AtZero.join _ _ _ _ E0) as [s1 [Y Z]].
 pose proof (assigned _ _ _ _ a (WordData.var _ _ _ (fresh_scope ns node _ u (V b) ltac:(discriminate) A)) Y) as T1;subst s1.
 assert (J:gives (set_var slot (V a) (set_var node (V b) u)) (ref nl) c)
 by (apply WordData.var;do 2 (apply fresh_scope;[discriminate|]);exact C).
 pose proof (assigned _ _ _ _ _ J Z) as T;subst t.
 set (k:=set_var level (V c) (set_var slot (V a) (set_var node (V b) u))).
 assert (K:has out d k) by (do 3 (apply fresh_scope;[discriminate|]);exact D).
 assert (U:has slot a k) by (apply fresh_scope;[discriminate|apply WordData.local]).
 assert (Vn:has node b k) by (do 2 (apply fresh_scope;[discriminate|]);apply WordData.local).
 split.
 - split;[|exists d;exact K]. intros x y P Q _ R.
   pose proof (equal _ _ _ _ P U) as ->. pose proof (equal _ _ _ _ Q Vn) as ->. exact (F R).
 - split;[|exact M]. split;[do 3 (apply fresh_scope;[discriminate|]);exact G|].
   exists b,a,c,d;split;[exact Vn|]. split;[exact U|]. split;[apply WordData.local|exact K].
Qed.
