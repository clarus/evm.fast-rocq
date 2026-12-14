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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Triple.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError.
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
Implicit Types (Q:World->list Pair->Prop) (i j:N) (e:exp 64) (key:varname).
Import Saturating.
Import Reservoir.
Import Spill.
Import StateGas CoreWrites.
Import InheritCode.

Lemma select s a x r t :ptr (image s) ev a->has rep x s->run choose_rep s r t->
 r=None /\ image t=image s /\ exists y,has rep y t /\ w2n y<=w2n (read (image s) a 192).
Proof.
 intros P A H.
 destruct (FrameFields.compared _ _ _ _ _ _ _ _ H) as (w&v0&W0&V0&G).
 pose proof (FrameStore.scalar s _ _ a _ P W0) as B. injection B as B;subst w.
 change (eval s (ref rep)=Some (V x)) in A. unfold gives in V0;rewrite A in V0;injection V0 as <-.
 cbn [word_cmp] in G;rewrite word_lo_w2n in G.
 destruct (w2n (read (image s) a 192)<?w2n x) eqn:F.
 - destruct (LoopCases.set _ _ _ _ _ _ W0 G) as [-> ->]. split;[reflexivity|split;[reflexivity|]].
   eexists;split;[apply WordData.local|lia].
 - destruct (LoopCases.skip _ _ _ G) as [-> ->]. split;[reflexivity|split;[reflexivity|]].
   exists x;split;[exact A|apply N.ltb_ge,F].
Qed.
Definition delta m a i x := write m a i (word_sub (read m a i) x).
Definition repay_with m a x :=delta (delta (add_at a 64 x m) a 72 x) a 192 x.
Definition subfield i := FrameStore.put ev i (Op Sub [FrameCode.field ev i;ref rep]).
Lemma minus s a i x r t :ptr (image s) ev a->has rep x s->run (subfield i) s r t->
 r=None /\ image t=delta (image s) a i x /\ locals t=locals s.
Proof.
 intros P A H. destruct (FrameStore.store _ _ _ _ _ _ _ P H) as (v&Y&C).
 assert (exists w,gives s (FrameCode.field ev i) w) as (w&G).
 { cbn [eval OPT_MMAP] in Y.
   destruct (eval s (FrameCode.field ev i)) as [[[w]| | ]|] eqn:Z;try discriminate Y.
   - exists w;exact Z.
   - destruct (eval s (ref rep));discriminate Y.
   - destruct (eval s (ref rep));discriminate Y. }
 pose proof (FrameStore.scalar _ _ _ _ _ P G) as K. injection K as ->.
 pose proof (WordData.sub _ _ _ _ _ G (var _ _ _ A)) as V0.
 unfold gives in V0;rewrite V0 in Y;injection Y as <-. exact (C _ eq_refl).
Qed.
Lemma after s a i x p r t :proper s->ptr (image s) ev a->has rep x s->
 run (Seq (subfield i) p) s r t->
 exists u,proper u /\ image u=delta (image s) a i x /\ has rep x u /\ run p u r t.
Proof.
 intros C P A H. destruct (LoopCases.seq _ _ _ _ _ (fun z u F=>proj1 (minus _ _ _ _ _ _ P A F)) H) as (u&E&G).
 destruct (minus _ _ _ _ _ _ P A E) as [_ [T L]].
 exists u;split;[exact (proper_end _ _ _ _ (proj1 E) C)|].
 split;[exact T|split;[exact (CellVars.read_set _ _ _ _ A L)|exact G]].
Qed.


Lemma plus_gas s a x r t :ptr (image s) ev a->has rep x s->
 run (FrameStore.put ev 64 (Op Add [FrameCode.field ev 64;ref rep])) s r t->
 r=None /\ image t=add_at a 64 x (image s) /\ locals t=locals s.
Proof.
 intros P A H. destruct (FrameStore.store _ _ _ _ _ _ _ P H) as (v&Y&C).
 destruct (atom_add _ _ _ _ Y) as [z ->].
 pose proof (Spill.addition _ _ _ _ _ _ _ P A eq_refl Y) as R;subst z.
 exact (C _ eq_refl).
Qed.
Theorem effect s a p r t :proper s->ptr (image s) ev a->run (repay p) s r t->
 exists x u h,w2n x<=w2n (read (image s) a 192) /\ proper u /\
  image u=repay_with (image s) a x /\ run p u r h /\ image t=image h.
Proof.
 intros C P E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&h&V0&_&M&->).
 rewrite (FrameStore.scalar s _ _ a _ P V0) in M.
 set (w:=read (image s) a 72) in *.
 set (s0:=set_var rep (V w) s) in *.
 assert (A:has rep w s0) by apply WordData.local.
 destruct (LoopCases.seq _ _ _ _ _ (fun z u F=>proj1 (select s0 _ _ _ _ P A F)) M) as (g1&E1&B1).
 destruct (select s0 _ _ _ _ P A E1) as [_ [K1 [x [X W0]]]].
 assert (P1:ptr (image g1) ev a) by (rewrite K1;exact P).
 destruct (LoopCases.seq _ _ _ _ _ (fun z u F=>proj1 (plus_gas _ _ _ _ _ P1 X F)) B1) as (g2&E2&B2).
 destruct (plus_gas _ _ _ _ _ P1 X E2) as [_ [K2 L]].
 assert (P2:ptr (image g2) ev a) by (rewrite K2;exact P1).
 pose proof (proper_end _ _ _ _ (proj1 E2) (proper_end _ _ _ _ (proj1 E1) C)) as C2.
 destruct (after _ _ _ _ _ _ _ C2 P2 (CellVars.read_set _ _ _ _ X L) B2) as (g3&C3&K3&Y&B3).
 assert (P3:ptr (image g3) ev a) by (rewrite K3;exact P2).
 destruct (after _ _ _ _ _ _ _ C3 P3 Y B3) as (u&C4&K4&_&U).
 exists x,u,h;split;[exact W0|split;[exact C4|split;[rewrite K4,K3,K2,K1;reflexivity|auto]]].
Qed.
