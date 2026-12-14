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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).

(** Traversal within a single function invocation. Calls introduce a new
    root. The traversal below follows the caller's continuation. *)
Definition hit xs e p s := forall n,cap xs (While e p)=Some n->
 forall fuel,tally fuel e p Population.single s<=n.
Inductive orbit e p (s:VM) : VM->Prop :=
| here : orbit e p s s
| there t u r : orbit e p s t->enabled e t->
  evaluate (p,dec_clock t)=(r,u)->onward r=true->orbit e p s u.
Lemma append e p s t u : orbit e p s t->orbit e p t u ->orbit e p s u.
Proof. intros A B;induction B;[exact A|eapply there;eassumption]. Qed.
Lemma prefix e p s u r n : enabled e s->evaluate (p,dec_clock s)=(r,u)->onward r=true->
 (forall fuel,tally fuel e p Population.single s<=n)->
 forall fuel,tally fuel e p Population.single u<=n.
Proof.
 intros (w&W&T&Z) J R H fuel. specialize (H (S fuel)).
 cbn [tally] in H;rewrite W,T,Z,J,R in H;lia.
Qed.
Lemma after xs e p s t : hit xs e p s->orbit e p s t->hit xs e p t.
Proof.
 intros H A. induction A;[exact H|].
 intros n B. eapply prefix;[| | |exact (IHA n B)];eassumption.
Qed.
Fixpoint scan xs p s {struct p} : Prop :=
 match p with
 | Seq l r=>scan xs l s /\ forall t,run l s None t->scan xs r t
 | Dec key sh e q=>forall v,eval s e=Some v->sh=shape_of v->scan xs q (set_var key v s)
 | If _ y n=>scan xs y s /\ scan xs n s
 | DecCall key sh f es q=>
   forall vs v u,OPT_MMAP (eval s) es=Some vs->from s f vs (Some (panSem.Return v)) u ->
   scan xs q (Meter.later s key v u)
 | Call (Some (_,Some (id,(key,q)))) f es=>
   forall vs v u,OPT_MMAP (eval s) es=Some vs->from s f vs (Some (Exception id v)) u ->
   scan xs q (Meter.later s key v u)
 | While e q=> live p s-> hit xs e q s /\
    forall u,orbit e q s u->live p u ->enabled e u ->scan xs q (dec_clock u)
 | _=>True end.
Fixpoint unused xs p :=
 match p with
 | Seq l r | If _ l r => (unused xs l && unused xs r)%bool
 | Dec _ _ _ q |DecCall _ _ _ _ q|Call (Some (_,Some (_,(_,q)))) _ _ =>unused xs q
 | While e q => match cap xs p with Some _=>false|None=>unused xs q end
 | _=>true end.
Lemma quiet xs p : unused xs p=true->forall s,scan xs p s.
Proof.
 revert p. fix IH 1.
 intros p H s. destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f args|x sh f args q| | | | | | |];
 cbn [unused] in H;cbn [scan];try exact I.
 - intros;apply IH,H.
 - apply Bool.andb_true_iff in H as [A B]. split;[apply IH,A|intros;apply IH,B].
 - apply Bool.andb_true_iff in H as [A B]. split;[apply IH,A|apply IH,B].
 - destruct (cap xs (While e q)) eqn:L;[discriminate H|].
   intros _;split;[intros n E;congruence|intros;apply IH,H].
 - destruct k as [[vk [[id [y q]]|]]|];try exact I. intros;apply IH,H.
 - intros;apply IH,H.
Qed.
