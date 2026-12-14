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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal.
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
Import Partition.
Import Terminal.

Definition it := strlit "it".
Definition err := strlit "e".
Definition pos := strlit "p".
Definition lenkey := strlit "n".
Definition fail := Terminal.fault [lit 3].
Definition parse f := Call (Some (Some (Local,it),Some (strlit "RlpErr",(err,fail)))) f [ref pos;ref lenkey].
Definition begin f p := Dec it Quartet.four (panLang.RStruct [lit 0;lit 0;lit 0;lit 0])
 (Dec err One (lit 0) (Seq (parse f) p)).
Definition two f := forall vs p loc ret0,lookup_code installed f vs=Some (p,(loc,ret0))->
 exists a b,vs=[V a;V b].
Lemma parsed f s r t : two f-> HeapTest.marked BorrowReturn.readers f=true->proper s->pool s->
 run (parse f) s r t->viable r->
 r=None /\ stable s t /\ exists a b,has pos a t /\ has lenkey b t.
Proof.
 intros T0 M C P [E H] Y. unfold parse in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:A;[|reject E]. rewrite (proj1 C) in E.
 destruct (lookup_code _ _ _) as [[p [l ret0]]|] eqn:B;[|reject E].
 destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s l) in E. destruct (evaluate (p,Meter.entry s l)) as [[[| | | |v|id v| ]|] u] eqn:G;
 try solve [reject E|injection E as U T;subst;contradiction].
 - destruct (negb _);[reject E|]. destruct (is_valid_value _ _ _ _);[|reject E].
   injection E as <- <-.
   split;[reflexivity|split].
   + exact (from_neutral s u P (BorrowReturn.back _ M _ _ _ _ B (Meter.entry s l) _ _ C G)).
   + cbn [OPT_MMAP] in A.
     destruct (eval s (ref pos)) as [x|] eqn:X;[|discriminate A].
     destruct (eval s (ref lenkey)) as [y|] eqn:Z;[|discriminate A].
     injection A as <-. destruct (T0 _ _ _ _ B) as (a&b&Y0). injection Y0 as -> ->.
     exists a,b;split;[exact (CellVars.later s u it pos v a ltac:(discriminate) X)|
      exact (CellVars.later s u it lenkey v b ltac:(discriminate) Z)].
 - destruct (bool_decide _);[|injection E as U T;subst;contradiction]. destruct (FLOOKUP _ _);[|reject E].
   destruct (_ && _)%bool;[|reject E]. exfalso.
   fold (Meter.later s err v u) in E. exact (failed (Meter.later s err v u) _ _ _ (proper_end _ _ _ _ G C) (conj E H) Y).
Qed.

Ltac pair_args code fn :=
 intros vs p l ret0 L;unfold lookup_code in L;rewrite code in L;cbn [binding fn] in L;
 destruct (_ && _)%bool eqn:G in L;[|discriminate L];
 apply Bool.andb_true_iff in G as [_ M];apply bool_decide_spec in M;cbn [params] in M;
 destruct vs as [|x [|y vs]];repeat match goal with D:list.LIST_REL _ (_::_) _ |- _=> inversion D;clear D;subst end;
 match goal with D:list.LIST_REL _ nil _ |- _=>inversion D;clear D;subst end;
 cbn [snd] in *;destruct x as [[a]| | ],y as [[b]| | ];try solve [exfalso;congruence|discriminate];eexists;eexists;reflexivity.
Lemma item : two (strlit "rlp_item").
Proof. pair_args code_rlp_item guestFn_rlp_item. Qed.
Lemma full : two (strlit "rlp_decode_fully").
Proof. pair_args code_rlp_decode_fully guestFn_rlp_decode_fully. Qed.
Lemma entering f p s v t : two f->HeapTest.marked BorrowReturn.readers f=true->proper s->pool s->
 run (begin f p) s (Some (panSem.Return v)) t ->
 exists u h a b,proper u /\ stable s u /\ has pos a u /\ has lenkey b u /\
 run p u (Some (panSem.Return v)) h /\ image t=image h.
Proof.
 intros A B C P E.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (x&u&_&_&G&->).
 destruct (Unpack.scope _ _ _ _ _ _ _ G) as (y&h&_&_&J&->).
 set (g:=set_var err y (set_var it x s)).
 destruct (Unpack.separate _ _ _ _ _ J) as [[W Y]|(d&H&K)].
 - contradiction (W (proj1 (parsed f g _ _ A B C P Y Logic.I))).
 - destruct (parsed f g _ _ A B C P H Logic.I) as [_ [F [a [b [U T]]]]].
   exists d,h,a,b. split;[exact (outcome_ok _ _ _ _ (C:proper g) H)|split;[exact F|]].
   split;[exact U|split;[exact T|split;[exact K|reflexivity]]].
Qed.
Lemma after_image s t u : image t=image u->stable s t ->stable s u.
Proof.
 intros A [P [H K]]. injection A as L R.
 split;[exact (same_pool _ _ (eq_sym L) P)|split;[unfold same;rewrite <-L;exact H|rewrite <-R;exact K]].
Qed.
