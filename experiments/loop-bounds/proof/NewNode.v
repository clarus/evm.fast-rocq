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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice HeaderReturn HeapRoom HeapAddress LastDigit Triple.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite.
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
Import FrameFields Completion Unpack WordData Spine.
Implicit Types (g worldB:World) (f:funname) (R:WorldFlow.relation).
Import Borrow Spine SpineWrite.
Import Borrow Spine SpineWrite WordData.
Import BorrowWrite Borrow.
Import BorrowPush.
Import BorrowStep.
Import BorrowLoop.
Import BorrowMark.
Import Borrow FrameFields Completion Unpack WordData Spine SpineWrite.
Implicit Types (len low off:N).
Import Partition.
Import Partition.
Implicit Types (keys:list varname).
Import Partition LowerWrite.

Definition creates len f := forall s vs v t,proper s->pool s->
 from s f vs (Some (panSem.Return v)) t ->
 exists a,v=V a /\ room a len /\ stable s t.
Lemma allocated s v t p len keys :
 len<2^64->proper s->pool s->TableGuard.one keys s->
 fill len keys p->
 run (DecCall nd One HeapExact.addr [lit len] p) s (Some (panSem.Return v)) t ->
 exists a,v=V a /\ room a len /\ stable s t.
Proof.
 intros M C P I F E. destruct (binding_run _ _ _ _ _ _ _ _ C E)
   as (u&z&(vs&V0&B)&[(x&h&->&Y&H&->)|(X&J&_)]).
 - injection V0 as <-. destruct (Partition.alloc _ _ _ _ C P B) as (a&->&R&K).
   rewrite WordData.natural in R by exact M. set (g:=Meter.later s nd (V a) u) in *.
   assert (S:TableGuard.one keys g).
   { intros y A b G. unfold g,Meter.later in G. cbn [set_var set_locals locals] in G.
     rewrite FLOOKUP_UPDATE in G. destruct (decide _);[injection G as <-;reflexivity|exact (I _ A _ G)]. }
   destruct (F g a _ _ (from_end _ _ _ _ _ C B) (proj1 K) R (WordData.local _ _ _) S H) as [-> T].
   exists a. split;[reflexivity|split;[exact R|exact (Partition.chain s g h K T)]].
 - subst z;contradiction.
Qed.
Ltac prepare code fn keys len :=
 intros s vs v t C P (p&l&ret0&L&E&_);
 unfold lookup_code in L;rewrite code in L;cbn [binding fn] in L;
 destruct (_ && _)%bool eqn:G in L;[|discriminate L];
 apply Bool.andb_true_iff in G as [_ M];apply bool_decide_spec in M;cbn [params] in M;
 repeat match goal with D:list.LIST_REL _ (_::_) _ |- _=> inversion D;clear D;subst end;
 match goal with D:list.LIST_REL _ nil _ |- _=>inversion D;clear D;subst end;
 cbn [snd] in *; injection L as J K Z;subst p l ret0;
 cbn [routine fn panLang.body] in E;
 match type of E with run _ ?g _ _ =>
 eapply (allocated g v t _ len keys);[lia|exact C|exact P| | |exact E] end.
Ltac typed :=
 intros y O z A;repeat destruct O as [O|O];try contradiction;subst y;
 cbn [Meter.entry set_locals locals] in A;
 repeat match type of A with context[FLOOKUP (_ |+ (_, _)) _]=>rewrite FLOOKUP_UPDATE in A end;
 vm_compute in A;injection A as <-;congruence.
Ltac fill_node := repeat (apply put_field;[lia|vm_compute;reflexivity|]);apply LowerWrite.finish.
Theorem hash : creates 32 (strlit "node_new_hashed").
Proof. prepare code_node_new_hashed guestFn_node_new_hashed [strlit "hash"] 32;[typed|fill_node]. Qed.
Theorem leaf : creates 64 (strlit "node_new_leaf").
Proof.
 prepare code_node_new_leaf guestFn_node_new_leaf
 [strlit "nib";strlit "nlen";strlit "vptr";strlit "vlen"] 64;[typed|fill_node].
Qed.
Theorem extension : creates 56 (strlit "node_new_ext").
Proof.
 prepare code_node_new_ext guestFn_node_new_ext [strlit "nib";strlit "nlen";strlit "child"] 56;[typed|fill_node].
Qed.
Theorem branch : creates 176 (strlit "node_new_branch").
Proof.
 prepare code_node_new_branch guestFn_node_new_branch (@nil varname) 176;[intros y O;contradiction|apply LowerWrite.zero;fill_node].
Qed.
