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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan.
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
Import FrameFields WordData.
Implicit Types (key otherkey:varname) (stk l:list (word 64)) (fuel:nat).

Definition arena := Scratch.arena.
Definition cursor s a := FLOOKUP (globals s) arena=Some (V a).
Definition same s t := FLOOKUP (globals t) arena=FLOOKUP (globals s) arena.
Definition pitch k := 1<=k<=88.
Definition occupied k s a :=
 mapped a /\ exists g,cursor s g /\ (a=g \/ w2n g+k<=w2n a).
Definition preserved k s t := same s t /\
 forall a,occupied k s a->memory t a=memory s a.
Definition top := strlit "top".
Definition front stk := match stk with nil=>W 0|x::_=>x end.
Definition above k a stk := forall b,In b stk -> w2n a+k<=w2n b.
Fixpoint linked k s stk := match stk with
 | nil=>True
 | a::l=>occupied k s a /\ memory s a=Word (front l) /\ above k a l /\ linked k s l end.
Definition stack k s stk := has top (front stk) s /\ linked k s stk.
Definition depth stk := N.of_nat (List.length stk).
Definition space k a := (N.min (hi+k) (w2n a)-lo)/k.
Definition capacity k := (hi+k-lo)/k.
Definition left k s := match FLOOKUP (globals s) arena with
 | Some (Val (Word w))=>space k w |_=>0 end.
Lemma known s a k : cursor s a->left k s=space k a.
Proof. intros H. unfold left;rewrite H;reflexivity. Qed.
Lemma cap k s : pitch k->left k s<=capacity k.
Proof.
 intros P. unfold left. destruct (FLOOKUP _ _) as [[[w]| | ]|];try apply N.le_0_l.
 unfold space,capacity. unfold pitch in P;apply N.Div0.div_le_mono;lia.
Qed.
Lemma decrease k a b : pitch k ->mapped b ->w2n b+k<=w2n a->space k b+1<=space k a.
Proof.
 intros P M H. unfold mapped in M. unfold space,pitch in *.
 rewrite <-N.div_add by lia. apply N.Div0.div_le_mono;lia.
Qed.
Lemma decrease_ptr k s t a b : pitch k->mapped b->w2n b+k<=w2n a->
 cursor s a ->cursor t b ->left k t+1<=left k s.
Proof. intros P M H A B. rewrite (known _ _ _ A),(known _ _ _ B);apply decrease;assumption. Qed.
Lemma skip k s : preserved k s s.
Proof. split;[reflexivity|intros;reflexivity]. Qed.
Lemma shift k s t a : same s t ->occupied k s a->occupied k t a.
Proof. intros U [M [g [A B]]]. split;[exact M|exists g;split;[unfold cursor;rewrite U;assumption|assumption]]. Qed.
Lemma trans k s t u : preserved k s t->preserved k t u->preserved k s u.
Proof.
 intros [X F] [Y G]. split;[unfold same in *;congruence|].
 intros a A. rewrite (G _ (shift _ _ _ _ X A)),(F _ A);reflexivity.
Qed.
Lemma saved k s t stk :
 (forall a,occupied k s a->occupied k t a /\ memory t a=memory s a)->
 linked k s stk->linked k t stk.
Proof.
 intros H. induction stk as [|a l IH];[auto|]. intros (P&A&Y&M).
 destruct (H _ P) as [Q B];split;[exact Q|split;[congruence|split;auto]].
Qed.
Lemma member k s stk : linked k s stk->forall a,In a stk->occupied k s a.
Proof.
 induction stk as [|b l IH];[intros _ a J;contradiction|].
 intros [P [_ [_ H]]] a [E|J];[subst;assumption|apply IH;assumption].
Qed.
Lemma holds k s t stk : preserved k s t->linked k s stk->linked k t stk.
Proof. intros [X F]. apply saved. intros a A;split;[exact (shift _ _ _ _ X A)|apply F,A]. Qed.
Lemma keeps k s t stk : preserved k s t->has top (front stk) t->stack k s stk->stack k t stk.
Proof. intros P T [_ H]. split;[assumption|exact (holds _ _ _ _ P H)]. Qed.
Lemma room k s t : same s t->left k t=left k s.
Proof. intros M. unfold left;rewrite M;reflexivity. Qed.
Lemma counted a l : depth (a::l)=1+depth l.
Proof. unfold depth;cbn [List.length]. rewrite Nat2N.inj_succ;lia. Qed.
Lemma empty k s : has top (W 0) s->stack k s [].
Proof. intros H;split;[exact H|exact Logic.I]. Qed.
