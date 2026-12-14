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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow LastDigit DigitLength DigitStore DigitOut DigitMemory DivideCode DivideData .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr LocalKind DigitsArea DigitsScope DigitsWrite .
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
Import Completion WordData FrameFields.
Implicit Types (key other:varname) (e expr arg:exp 64) (i j k len:N) (f:funname).
Implicit Types (base:word 64) (size count digit:N).
Import DigitsArea.
Implicit Types (L:Context).
Import DigitsScope WordData.
Import DigitsWrite.

Definition loop_step base L (P:VM->Prop) e p :=
 forall s,Buffer.area base 640->proper s->state_of base L s->P s->enabled e s->
 forall r t,run p (dec_clock s) r t->viable r->patch base s t /\ (stays r->P t).
Lemma walk base L (P:VM->Prop) e p s r t :stable L p=true->loop_step base L P e p->
 Buffer.area base 640->proper s->state_of base L s->P s->run (While e p) s r t->viable r->
 patch base s t.
Proof.
 intros M A Y C X I [E H] R. remember (clock s) as k eqn:J;revert s J C X I E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J C X I E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:W;try (HeapFlow.reject E).
 destruct (negb _) eqn:T;[|injection E as U V;subst;apply DigitsArea.same].
 destruct (clock s=?0) eqn:B;[HeapFlow.reject E|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [z u] eqn:F.
 assert (V:viable z) by (destruct z as [[]|];try exact Logic.I;HeapFlow.reject E).
 assert (K:run p (dec_clock s) z u) by (split;[exact F|destruct z as [[]|];try contradiction;split;discriminate]).
 destruct (A s Y C X I ltac:(exists w;auto) z u K V) as [G U].
 pose proof (evaluate_clock _ _ _ _ F) as D. cbn [clock dec_clock set_clock] in D. apply N.eqb_neq in B.
 destruct z as [[]|];try (injection E as T0 U0;subst;exact G);
 exact (DigitsArea.join _ _ _ _ G (IH (clock u) ltac:(lia) u eq_refl (proper_end _ _ _ _ F C)
    (DigitsArea.move _ _ (dec_clock s) _ _ _ M C X K Logic.I G) (U Logic.I) E)).
Qed.
Definition tag key i L:Context:=(key,literal (W i))::L.
Lemma up base L key arg p k:stable L p=true->k<=16->gives_word base L arg (W k)->
 (forall i,i<k->clean base (tag key i L) p)->
 clean base L (While (Cmp Lower (ref key) arg) p).
Proof.
 intros M K A Z s r t Y C I E R. refine (walk _ _ (fun _=>True) _ _ _ _ _ M _ Y C I Logic.I E R).
 intros u Y1 C1 I1 _ G z h F B. split;[|auto].
 destruct (ReachGuard.test false _ _ u G) as (w&b&X&D&T).
 specialize (A _ I1);unfold gives in A. rewrite A in D;injection D as <-.
 cbn [ReachGuard.index] in T. rewrite natural in T by lia.
 refine (Z (w2n w) T (dec_clock u) _ _ Y C1 _ F B).
 apply DigitsArea.add;[cbn [holds];rewrite id_n;exact X|exact I1].
Qed.
Definition bounded key k s:=exists w,has key w s /\ w2n w<=k.
Definition down key:=Cmp Lower (lit 0) (ref key).
Lemma march base L key p k :motion MinusOne key p=Some true->
 (forall i,0<i<=k->clean base (tag key i L) p)->
 loop_step base L (bounded key k) (down key) p.
Proof.
 intros M A s Y C I (w&X&H) G r t E R.
 destruct (ReachGuard.test false _ _ s G) as (a&b&B&D&T).
 change (has key b s) in D. unfold has in D,X. rewrite X in D;injection D as <-.
 cbn [ReachGuard.index] in T.
 split.
 - refine (A (w2n w) ltac:(lia) (dec_clock s) _ _ Y C _ E R).
   apply DigitsArea.add;[cbn [holds];rewrite id_n;exact X|exact I].
 - intros J. assert (K:Motion.returns r) by (destruct r as [[]|];try contradiction;exact Logic.I).
   pose proof (proj2 (MotionProof.sound _ _ _ _ M w (dec_clock s) r t X (proj1 E) K)) as U.
   exists (word_sub w (W 1)). split;[exact U|].
   pose proof (ReachGuard.retreat false w ltac:(cbn [ReachGuard.index];lia)) as N.
   cbn [ReachGuard.index] in N. unfold W;lia.
Qed.
