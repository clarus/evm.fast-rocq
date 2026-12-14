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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode Stationary TableGuard TableWrites TableTrace.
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
Import TableGuard.
Import TableWrites.
Import TableTrace.

Definition count_at a := plus a 24.
Definition size s a := theWord (memory s (count_at a)).
Definition stamp := Store (offset table 24) (ref count) : prog 64.
Lemma written s a w t r : has table a s->has count w s->run stamp s r t->
  r=None /\ size t a=w /\ locals t=locals s.
Proof.
 intros A B [E R]. unfold stamp in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 assert (Y:gives s (offset table 24) (count_at a)) by (apply WordData.add;[exact A|reflexivity]).
 unfold gives,V in Y. change (eval s (ref count)=Some (ValWord w)) in B. rewrite Y,B in E.
 cbn [ValWord flatten mem_stores] in E. unfold mem_store in E.
 destruct (classical_dec _);[|reject E]. injection E as <- <-.
 split;[reflexivity|split;[|reflexivity]]. unfold size;cbn [set_memory memory]. unfold UPDATE.
 destruct (decide _);[reflexivity|congruence].
Qed.
Definition one_leaf := record [leaf].
Lemma same_leaf s t a : one_leaf s a->locals t=locals s->one_leaf t a.
Proof. unfold one_leaf,record,has,one. intros H X;rewrite X;exact H. Qed.
Lemma paid s t a w r : TableGuard.separate ->one_leaf s a->has count w s->
 live bottom s->run bottom s r t->size t a=w.
Proof.
 intros M A W L E.
 change (live (Seq shuffle (Seq stamp finish)) s) in L.
 destruct (after _ _ _ _ _ L E) as [[B F]|(u&F&N&G)].
 - contradiction (B (proj1 (preserves shuffle eq_refl _ _ _ F))).
 - pose proof (proj2 (preserves shuffle eq_refl _ _ _ F)) as U.
   assert (T:one_leaf u a) by exact (same_leaf _ _ _ A U).
   destruct (after _ _ _ _ _ N G) as [[B J]|(h&J&X&Y)].
   + contradiction (B (proj1 (written _ _ _ _ _ (proj1 T) (CellVars.read_set _ _ _ _ W U) J))).
   + destruct (written _ _ _ _ _ (proj1 T) (CellVars.read_set _ _ _ _ W U) J) as [_ [H V]].
     destruct (protected M _ _ _ _ X (same_leaf _ _ _ T V) Y) as [R _].
     unfold size,count_at. rewrite R. exact H.
Qed.
Definition previous := Op Sub [panLang.Load One (offset table 24);lit 1] : exp 64.
Definition lower w := word_sub w (W 1).
Lemma decrement s a v0 : has table a s->eval s previous=Some v0 ->v0=V (lower (size s a)).
Proof.
 intros A E. pose proof (WordData.add _ _ _ _ _ (WordData.var _ _ _ A) (lit_ok s 24)) as H.
 unfold gives,previous in *. cbn [eval OPT_MMAP lit] in E. fold (offset table 24) in H.
 rewrite H in E. cbn [V ValWord mem_load mem_load_f is_wf_shape] in E.
 destruct (classical_dec _);[|discriminate E]. unfold size,count_at,plus.
 destruct (memory s (word_add a (W 24)));injection E as <-;reflexivity.
Qed.
