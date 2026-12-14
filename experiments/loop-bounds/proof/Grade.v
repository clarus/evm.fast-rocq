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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
Import FrameCode FrameFields FrameCall FrameContract.
Implicit Types (b k n:N).

(** Modes at a program point in a live frame. The first two retain a
    ready frame. Terminal permits a changed frame after a strict decrease. *)
Inductive Level := Open | Charged | Terminal | Closed.
Definition relation (l:Level) k n m :=
 match l with
 | Open=>n<=k /\ ready m
 | Charged=>n<k /\ ready m
 | Terminal=>n<k
 | Closed=>False end.
Definition has_level J l k m := exists n,J m n /\ relation l k n m.
Definition later J k m := exists n,J m n /\ n+1<=k+active m.
Definition post J target final k r m :=
 match r with
 | None => has_level J final k m
 | Some (panSem.Return _) => has_level J target k m
 | Some (Exception id _) => id=exception->later J k m
 | Some (FinalFFI _) => True
 | _=>False end.
Definition ensures J target p initial final :=
 forall s k r t,proper s->has_level J initial k (image s)->run p s r t->
 post J target final k r (image t).
Definition callee J name vs target :=
 forall s n r t,proper s->J (image s) n->ready (image s)->from s name vs r t->
 post J target Closed n r (image t).
Definition specification J name target := forall vs,callee J name vs target.
Definition can_weaken src dst :=
 match src,dst with
 | Closed,_|Open,Open|Charged,Open|Charged,Charged|Charged,Terminal|Terminal,Terminal=>true
 | _,_=>false end.
Definition both l (h:Level) :=
 match l,h with
 | Open,Terminal|Terminal,Open=>None
 | Closed,_ =>Some h
 | _,Closed =>Some l
 | Open,_|_,Open =>Some Open
 | Terminal,_|_,Terminal =>Some Terminal
 | _,_=>Some Charged end.
Definition onward_level l (h:Level) :=
 match l,h with
 | Open,_=>Some h
 | Charged,Open=>Some Charged
 | Charged,_=>Some h
 | _,_=>None end.
Lemma imply J src dst k m : can_weaken src dst=true->
 has_level J src k m->has_level J dst k m.
Proof.
 intros A (n&I&H). exists n;split;[exact I|].
 destruct src,dst;try discriminate A;cbn [relation] in *;try tauto. split;[lia|tauto].
Qed.
Lemma after_join J target a1 a2 a3 k r m : both a1 a2=Some a3->
 (post J target a1 k r m \/ post J target a2 k r m)->post J target a3 k r m.
Proof.
 intros A H. destruct r as [z|];[tauto|].
 assert (B:can_weaken a1 a3=true /\ can_weaken a2 a3=true)
 by (destruct a1,a2;try discriminate A;injection A as A;subst;auto).
 destruct H as [X|Y];[exact (imply _ _ _ _ _ (proj1 B) X)|exact (imply _ _ _ _ _ (proj2 B) Y)].
Qed.
Lemma delayed_open J l k m : has_level J l k m -> later J k m.
Proof.
 intros (n&I&T). exists n;split;[exact I|].
 destruct l;cbn [relation] in T;try contradiction;try lia.
 rewrite (awake _ (proj2 T));lia.
Qed.
Lemma compose l (h:Level) l1 k n b m m1 :
 onward_level l h=Some l1->relation l k n m->relation h n b m1->relation l1 k b m1.
Proof.
 destruct l,h;cbn [onward_level];intros A X Y;try discriminate A;injection A as A;subst;
 cbn [relation] in *;try tauto;try lia;solve [split;[lia|tauto]].
Qed.
Lemma open_frame l (h:Level) l1 k n m : onward_level l h=Some l1->relation l k n m->n<=k /\ ready m.
Proof. destruct l;try discriminate;cbn [relation];intros _ H;solve [split;[lia|tauto]]. Qed.
Lemma call J l (h:Level) l1 k name vs s r t : callee J name vs h->onward_level l h=Some l1->
 proper s ->has_level J l k (image s)->from s name vs r t->post J l1 Closed k r (image t).
Proof.
 intros C A P (n&I&R) E.
 destruct (open_frame _ _ _ _ _ _ A R) as [B Y].
 pose proof (C _ _ _ _ P I Y E) as U. destruct r as [[]|];try exact U.
 - destruct U as (b&X&V). exists b;split;[exact X|exact (compose _ _ _ _ _ _ _ _ A R V)].
 - intros G. destruct (U G) as (b&X&V). exists b;split;[exact X|lia].
Qed.
Lemma function J name target : specification J name target ->
 (target=Terminal \/ target=Charged)->action J name ready.
Proof.
 intros M A s k vs P I R. split.
 - intros t [v F]. destruct (M _ _ _ _ _ P I R F) as (n&N&T).
   exists n;split;[exact N|]. destruct A as [-> | ->];cbn [relation] in T;tauto.
 - intros err t F. exact (M _ _ _ _ _ P I R F eq_refl).
Qed.
