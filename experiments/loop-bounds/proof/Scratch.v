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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances LastDigit ScratchArena BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).
Import FrameCongruence.
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall Grade GradeTable.
Implicit Types (l:Level) (k n:N).
Import ChargeGas.
Implicit Types (Q:World->list Pair->Prop).
Import CoreWrites.
Import FrameLocal.
From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields FrameChain FrameLocal WordData.
Implicit Types (i j:N).
Import Trap.

Definition arena := strlit "scratch_ptr".
Definition here := strlit "p".
Definition after := strlit "q".
Definition size := strlit "n".
Definition fresh a n := align 3 (word_sub a (W n)).
Definition reserve m x := world (FrameFields.reg m |+ (arena,V x)) (mem m).
Lemma place s r t key e w :
 gives s e w -> run (Assign Global key e) s r t ->
 r=None /\ t=set_global key (V w) s.
Proof.
 intros A [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold gives in A;rewrite A in E. destruct (is_valid_value _ _ _ _);[|reject E].
 injection E as U T. auto.
Qed.
Lemma positioned s a n : has here a s->has size (W n) s->
 gives s (Op And [Op Sub [ref here;ref size];Op Sub [lit 0;lit 8]]) (fresh a n).
Proof.
 intros P N0. unfold gives;cbn [eval OPT_MMAP lit ref]. unfold has in P,N0.
 rewrite P,N0.
 change (Some (V (word_and (word_sub a (W n))
  (word_and (word_sub (W 0) (W 8)) (word_1comp (W 0)))))=Some (V (fresh a n))).
 change (word_1comp (W 0)) with (@word_T 64).
 unfold fresh. rewrite (proj1 (proj2 (WORD_AND_CLAUSES _))),align_bitwise_and;reflexivity.
Qed.
Definition result s a n r t := r=Some (panSem.Return (V (fresh a n))) /\
 image t=reserve (image s) (fresh a n).
Lemma changed s a n r t : proper s->ptr (image s) arena a->has size (W n) s->
 run (routine guestFn_scratch_alloc) s r t->relevant r->result s a n r t.
Proof.
 intros C P N0 E R. cbn [routine guestFn_scratch_alloc body] in E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (P:gives s (Var Global arena) a) E) as (u&A&->).
 set (g:=set_var here (V a) s) in *.
 pose proof (guarded _ _ _ g _ _ C A R) as B.
 pose proof (positioned g a n (WordData.local _ _ _) (FrameFields.other s here size _ _ ltac:(discriminate) N0)) as X.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ X B) as (h&D&->).
 set (i0:=set_var after (V (fresh a n)) g) in *.
 pose proof (guarded _ _ _ i0 _ _ C D R) as L.
 assert (Y:gives i0 (ref after) (fresh a n)) by (apply var,WordData.local).
 destruct (LoopCases.seq _ _ _ _ _ (fun z t1 F=>proj1 (place i0 _ _ arena _ _ Y F)) L) as (j&G&H).
 destruct (place i0 _ _ arena _ _ Y G) as [_ ->].
 destruct (LoopCases.ret _ _ _ _ _ (Y:gives (set_global arena (V (fresh a n)) i0) (ref after) (fresh a n)) H) as [-> ->].
 split;reflexivity.
Qed.
Theorem spec s a n r t : proper s->ptr (image s) arena a->
 from s (strlit "scratch_alloc") [V (W n)] r t->relevant r->result s a n r t.
Proof.
 intros C P (p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_scratch_alloc in L.
 cbn [Witness.binding guestFn_scratch_alloc] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (changed u a n _ _ C P eq_refl E) end.
Qed.
Lemma room a n : n<=w2n a->w2n (fresh a n)+n<= w2n a /\ w2n (fresh a n) mod 8=0.
Proof.
 intros A. pose proof (word_span a). unfold fresh. rewrite w2n_align.
 rewrite word_sub_w2n;[|rewrite word_ls_w2n;apply N.leb_le;rewrite natural by lia;exact A].
 rewrite natural by lia. change (2^3) with 8. lia.
Qed.
