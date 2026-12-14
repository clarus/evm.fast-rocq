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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode.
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

Lemma move s a b r t :ptr (image s) ev a->has child b s->run share s r t->
 r=Reservoir.ok /\ image t=failed (image s) a b.
Proof.
 intros A B H.
 destruct (store_add _ _ _ _ _ _ _ A B H) as (u&J&L&G&_).
 assert (K:ptr (image u) ev a) by (rewrite J;exact A).
 pose proof (CellVars.read_set s u _ _ B L) as Y.
 destruct (store_add _ _ _ _ _ _ _ K Y G) as (h&M&T&U&_).
 assert (N:ptr (image h) ev a) by (rewrite M;exact K).
 destruct (store_add _ _ _ _ _ _ _ N (CellVars.read_set _ _ _ _ Y T) U) as (d0&D&_&R&_).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok d0 0) R) as [-> ->].
 split;[reflexivity|]. change (image d0=failed (image s) a b).
 rewrite D,M,J. reflexivity.
Qed.
Theorem effect s a b r t :ptr (image s) ev a->from s back [V b] r t->
 r=Reservoir.ok /\ image t=failed (image s) a b.
Proof.
 intros P (p&loc&ret&A&F&_). unfold lookup_code,back in A.
 rewrite code_incorporate_child_on_error in A.
 cbn [Witness.binding guestFn_incorporate_child_on_error] in A.
 destruct (_ && _)%bool;[|discriminate A]. injection A as K L U;subst p loc ret.
 match type of F with run _ ?g _ _ =>exact (move g a b _ _ P eq_refl F) end.
Qed.
Lemma after s a b r t :proper s->ptr (image s) ev a->has child b s->run (invoke1 back (ref child)) s r t->
 r=None /\ image t=failed (image s) a b /\ locals t=locals s.
Proof.
 intros P A B E.
 destruct (Unpack.direct (Some None) _ _ _ _ _ P E) as (u&z&(vs&F&H)&K).
 cbn [OPT_MMAP] in F. change (eval s (ref child)=Some (V b)) in B. rewrite B in F;injection F as <-.
 destruct (effect _ _ _ _ _ A H) as [-> W0].
 destruct K as [(v&_&->&->)|(H0&_)];[split;[reflexivity|split;[exact W0|reflexivity]]|contradiction].
Qed.
Lemma prefix s a b r t :proper s->ptr (image s) ev a->has child b s->run join s r t->
 exists u,proper u /\ image u=succeeded (image s) a b /\ run (repay append_logs) u r t.
Proof.
 intros P A B E.
 destruct (LoopCases.seq _ _ _ _ _ (fun z u H=>proj1 (after _ _ _ _ _ P A B H)) E) as (h&H&G).
 destruct (after _ _ _ _ _ P A B H) as [_ [W0 L]].
 assert (Y:ptr (image h) ev a) by (rewrite W0;exact A).
 destruct (store_add _ _ _ _ _ _ _ Y (CellVars.read_set _ _ _ _ B L) G) as (u&U&T&K&M).
 exists u;split;[|rewrite U,W0;auto].
 exact (proper_end _ _ _ _ (proj1 M) (proper_end _ _ _ _ (proj1 H) P)).
Qed.
