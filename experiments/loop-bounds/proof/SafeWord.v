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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence FillCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
Import FrameFields WordData.
Implicit Types (e:exp 64) (i j k:N).
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (stk l:list (word 64)) (fuel:nat).
Import Spine.
Import SpineAlloc.
Import SpineWrite.
Implicit Types (ks:list varname) (strict:bool).
Import SpineStep.
Import SpineFlow.
Import SpinePush.
Import SpineLoop.
Import SpineBound.
Import TrieSilence.
Import FillCode.

Definition named key s := exists w,has key w s.
Definition keeps key p := forall s t,proper s->named key s->run p s None t->named key t.
Definition undamaged p := forall s t,proper s->run p s None t ->Stationary.outside t=Stationary.outside s.
Lemma constant key p : motion unitUp key p=Some false->keeps key p.
Proof. intros M s t C [w W] E. exists w;exact (Carried.shrinks _ _ M _ _ _ W (proj1 E)). Qed.
Lemma set key e : keeps key (Assign Local key e).
Proof.
 intros s t C [w W] [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|discriminate E]. unfold is_valid_value in E.
 change (lookup_kvar Local key s) with (FLOOKUP (locals s) key) in E. rewrite W in E.
 destruct (bool_decide _) eqn:T;[|discriminate E]. apply bool_decide_spec in T.
 destruct v as [[x]| | ];try discriminate T.
 injection E as <-. exists x;apply WordData.local.
Qed.
Lemma compose key p q : keeps key p->keeps key q->keeps key (Seq p q).
Proof.
 intros A B s t C H E. destruct (Unpack.separate _ _ _ _ _ E) as [[W _]|(u&G&J)];[contradiction|].
 exact (B _ _ (outcome_ok _ _ _ _ C G) (A _ _ C H G) J).
Qed.
Lemma branch key e p q : keeps key p->keeps key q->keeps key (If e p q).
Proof.
 intros A B s t C H E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&W&J).
 destruct (negb _);[exact (A _ _ C H J)|exact (B _ _ C H J)].
Qed.
Lemma scope key otherkey sh e p : key<>otherkey->keeps key p->keeps key (Dec otherkey sh e p).
Proof.
 intros D M s t C [w W] E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&J&->).
 destruct (M (set_var otherkey v s) _ C (ex_intro (fun a=>has key a (set_var otherkey v s)) w (FrameFields.other s otherkey _ v _ D W)) J) as (x&H).
 exists x;apply FrameFields.save;assumption.
Qed.
Definition through p (R:VM->VM->Prop) := forall s t,proper s->run p s None t->R s t.
Lemma repeated e p R : Falls.plain p ->through p R ->(forall s,R s s)->
 (forall s t u,R s t->R t u->R s u)->(forall s t,R (dec_clock s) t->R s t) ->
 through (While e p) R.
Proof.
 intros Q P I A D s. remember (clock s) as n eqn:J;revert s J.
 induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 intros s J t C [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try discriminate E.
 destruct (negb _);[|injection E as <-;apply I].
 destruct (clock s=?0) eqn:Z;[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [z u] eqn:G.
 assert (F:Motion.returns z) by (destruct z as [[]|];try exact Logic.I;discriminate E).
 pose proof (Q _ _ _ G F) as B;subst z.
 pose proof (evaluate_clock _ _ _ _ G) as K. cbn [dec_clock set_clock clock] in K. apply N.eqb_neq in Z.
 exact (A s u t (D _ _ (P (dec_clock s) _ C (conj G normal)))
  (IH (clock u) ltac:(lia) u eq_refl t (proper_end _ _ _ _ G C) (conj E H))).
Qed.
Lemma loop key e p : Falls.plain p ->keeps key p->keeps key (While e p).
Proof.
 intros M A s t C W H.
 refine (repeated e p (fun u h=>named key u->named key h) M _ _ _ _ s t C H W).
 - intros u h D E P;exact (A _ _ D P E).
 - auto.
 - intros;auto.
 - intros;auto.
Qed.
Ltac derive :=
 first [apply constant;reflexivity|apply set|apply branch;derive|apply compose;derive|
 apply scope;[discriminate|derive]|apply loop;[SpineLoop.plain|derive]].
Lemma invoke f args key : TrieSilence.safe f->undamaged (Call (Some (Some (Local,key),None)) f args).
Proof.
 intros M s t C E.
 destruct (Unpack.direct (Some (Some (Local,key))) _ _ _ _ _ C E)
   as (u&z&(vs&_&B)&[(v&->&_&->)|(X&Y&_)]);[exact (M _ _ _ _ C B)|subst;contradiction].
Qed.
Lemma no_writes p : Stationary.silent p=true->undamaged p.
Proof. intros M s t C E;exact (Stationary.test _ M _ _ _ E). Qed.
Lemma join p q : undamaged p->undamaged q->undamaged (Seq p q).
Proof.
 intros M A s t C E. destruct (Unpack.separate _ _ _ _ _ E) as [[W _]|(u&G&J)];[contradiction|].
 exact (eq_trans (A _ _ (outcome_ok _ _ _ _ C G) J) (M _ _ C G)).
Qed.
Lemma unchanged e p : Falls.plain p->undamaged p->undamaged (While e p).
Proof.
 intros Q P. apply (repeated e p (fun s t=>Stationary.outside t=Stationary.outside s) Q P);
 intros;congruence || assumption.
Qed.
Lemma preserved k p : undamaged p->protects k p.
Proof.
 intros M s t L H. pose proof (M _ _ (Seen.ok _ _ L) H) as A.
 split;[exact (f_equal (fun v=>FLOOKUP (globals v) arena) A)|].
 intros a I. rewrite (Stationary.memory_eq _ _ A);reflexivity.
Qed.
