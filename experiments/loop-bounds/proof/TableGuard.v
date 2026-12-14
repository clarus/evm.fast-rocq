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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode Stationary.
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
Import Stationary.
Implicit Types (key otherkey:varname) (ks:list varname).

Definition table := strlit "t".
Definition nodes := strlit "nodes".
Definition leaf := strlit "leaf".
Definition count := strlit "count".
Definition offset key i := Op Add [ref key;lit i] : exp 64.
Definition on_node key i := Op Add [ref nodes;Panop Mul [ref key;lit 32];lit i] : exp 64.
Definition targets := [on_node (strlit "s") 0;on_node (strlit "g") 8;on_node (strlit "g") 16;
 on_node (strlit "p") 0;on_node leaf 0].
Definition separate := forall s a b e src,live (Store e src) s->In e targets ->
 has table a s->gives s e b->b<>plus a 24.
Definition guarded e :=
 if Syntax.expressions e (offset table 56) then true else
 if Syntax.expressions e (offset table 72) then true else
 if in_dec Syntax.expressions e targets then true else false.
Lemma other_slot s a i b : i<2^64->i<>24->has table a s->gives s (offset table i) b->b<>plus a 24.
Proof.
 intros M D H V. pose proof (WordData.add _ _ _ _ _ (WordData.var _ _ _ H) (lit_ok s i)) as A.
 unfold gives,offset in *. rewrite A in V. injection V as <-.
 intro E. exact (D (Cyclic.distinct a i 24 M ltac:(lia) E)).
Qed.
Lemma no_alias s a b e src : separate->guarded e=true->live (Store e src) s->
 has table a s->gives s e b->b<>plus a 24.
Proof.
 intros P. unfold guarded. destruct (Syntax.expressions _ _) as [->|].
 - intros _ _ H V. eapply other_slot;[| |exact H|exact V];lia.
 - destruct (Syntax.expressions _ _) as [->|].
   + intros _ _ H V. eapply other_slot;[| |exact H|exact V];lia.
    + destruct (in_dec _ _ _) as [Y|];[intros; eapply P;eassumption|discriminate].
Qed.
Definition one ks s := forall key,In key ks -> forall v,FLOOKUP (locals s) key=Some v->shape_of v=One.
Definition record ks s a := has table a s /\ one ks s.
Lemma bind ks s a key v : key<>table->record ks s a->shape_of v=One->
 record (key::ks) (set_var key v s) a.
Proof.
 intros D [H K] M. split;[apply FrameFields.other;[congruence|assumption]|].
 intros y J x. cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE.
 destruct (decide _) as [A|A].
 - intros E. injection E as <-;assumption.
 - apply K. destruct J;[congruence|assumption].
Qed.
Lemma weakened ks s a key : record (key::ks) s a->record ks s a.
Proof. intros [H K]. split;[exact H|]. intros x L;apply K;right;assumption. Qed.
Lemma close ks s t a key : record ks s a->record (key::ks) t a->record ks (restore key s t) a.
Proof.
 intros [H P] [Y K]. unfold record,has,one in *.
 cbn [restore set_locals locals]. split.
 - rewrite FLOOKUP_pan_res_var_thm. destruct (decide _);[subst|];assumption.
 - intros y J v. rewrite FLOOKUP_pan_res_var_thm. destruct (decide _);[subst;apply P,J|apply K;right;assumption].
Qed.
