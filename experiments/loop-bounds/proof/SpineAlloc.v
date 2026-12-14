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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine.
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
Import FrameFields WordData Completion Unpack.
Implicit Types (e:exp 64) (i j k:N).
Import FrameFields WordData Completion Unpack.
Implicit Types (key otherkey:varname) (stk l:list (word 64)) (fuel:nat).
Import Spine.

Definition alloc := strlit "scratch_alloc".
Definition change k s a t := exists g,cursor s g /\ a=Scratch.fresh g k /\ cursor t a /\ memory t=memory s.
Lemma parameters s r t : run (routine guestFn_scratch_alloc) s r t->exists g,cursor s g.
Proof.
 intros M. cbn [routine guestFn_scratch_alloc body] in M.
 destruct (Unpack.scope _ _ _ _ _ _ _ M) as ([[g]| | ]&u&E&H&_);try discriminate H.
 exists g;exact E.
Qed.
Lemma reserve s k v t : proper s->from s alloc [V (W k)] (Some (panSem.Return v)) t->
 exists a,v=V a /\ change k s a t.
Proof.
 intros C A. pose proof A as (p&l&ret0&L&E&T). unfold lookup_code,alloc in L;rewrite code_scratch_alloc in L.
 cbn [binding guestFn_scratch_alloc] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U I R;subst p l ret0.
 destruct (parameters _ _ _ E) as (g&H).
 destruct (Scratch.spec s g k _ _ C H A Logic.I) as [B M].
 injection B as B;subst v. exists (Scratch.fresh g k). split;[reflexivity|exists g].
 split;[exact H|split;[reflexivity|]]. injection M as J K.
 split;[unfold cursor;rewrite J,FLOOKUP_UPDATE;destruct (decide _);[reflexivity|exfalso;apply n;reflexivity]|exact K].
Qed.
Lemma below k g : pitch k->mapped (Scratch.fresh g k)->
 w2n (Scratch.fresh g k)+k<=w2n g.
Proof.
 intros P M. destruct (N.le_gt_cases k (w2n g)) as [B|B].
 - exact (proj1 (Scratch.room g k B)).
 - unfold pitch in P. unfold mapped,Scratch.fresh in M. rewrite w2n_align,w2n_sub in M.
   change (dimword 64) with (2^64) in M. change (2^3) with 8 in M.
   rewrite WordData.natural,N.mod_small in M by lia. unfold hi in M;lia.
Qed.
Lemma pushed k s a t b : pitch k->mapped a->change k s a t->occupied k s b->
 occupied k t b /\ w2n a+k<=w2n b.
Proof.
 intros P M (g&A&->&B&T) [Y [h [H U]]]. unfold cursor in A,H. rewrite A in H. injection H as <-.
 pose proof (below _ _ P M) as X.
 assert (K:w2n (Scratch.fresh g k)+k<=w2n b) by (destruct U as [->|];lia).
 split;[split;[exact Y|exists (Scratch.fresh g k);auto]|exact K].
Qed.
Lemma resumed key sh f args p s t : live (DecCall key sh f args p) s ->
 run (DecCall key sh f args p) s None t ->
 exists v u h,actual s f args (Some (panSem.Return v)) u /\ shape_of v=sh /\
 live p (Meter.later s key v u) /\ run p (Meter.later s key v u) None h /\
 t=restore key s h.
Proof.
 intros L [E H]. pose proof (ok _ _ L) as C.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [vs|] eqn:K;[|discriminate E].
 destruct (lookup_code _ _ _) as [[q [loc ret0]]|] eqn:M;[|discriminate E].
 destruct (clock s=?0) eqn:B;[discriminate E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s loc) in E. destruct (evaluate (q,Meter.entry s loc)) as [[[| | | |v| | ]|] u] eqn:G;try discriminate E.
 destruct (_ && _)%bool eqn:J;[|discriminate E].
 fold (Meter.later s key v u) in E.
 destruct (evaluate (p,_)) as [z h] eqn:Y. injection E as R T;subst z t.
 exists v,u,h. split.
 - exists vs;split;[exact K|]. exists q,loc,ret0. rewrite <- (proj1 C).
   split;[exact M|split;[split;[exact G|apply Unpack.finished]|exact Logic.I]].
 - split;[apply Bool.andb_true_iff in J as [J _];apply bool_decide_spec in J;exact J|].
   split;[exact (Successor.next _ _ _ _ L (Seen.resume _ _ _ _ _ _ _ _ _ _ _ _ K M B G J))|].
   split;[split;assumption|reflexivity].
Qed.
