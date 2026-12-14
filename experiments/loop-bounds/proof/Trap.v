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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour.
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

Definition relevant r := match r with
 | Some (Exception id _) => id=exception
 | Some (FinalFFI _)=>False
 | _=>True end.
Lemma required J target final k r m :
 (relevant r->Grade.post J target final k r m)->Grade.post J target final k r m.
Proof. destruct r as [[]|];simpl;intros H;auto. Qed.
Definition clean p := forall s v u,evaluate (p,s)<>(Some (Exception exception v),u).
Lemma through p q : clean p -> clean q -> clean (Seq p q).
Proof.
 intros A B s v u H. rewrite evaluate_unfold in H;cbn [evaluate_body] in H.
 rewrite fix_clock_evaluate in H. destruct (evaluate (p,s)) as [[r|] t] eqn:E.
 - injection H as H U;subst;exact (A _ _ _ E).
 - exact (B _ _ _ H).
Qed.
Ltac by_result :=
 intros s v u H;rewrite evaluate_unfold in H;cbn [evaluate_body] in H;
 try unfold sh_mem_store in H;
 repeat match type of H with context[match ?h with _ => _ end] => destruct h;try discriminate end.
Lemma no_store op e expr1 : clean (ShMemStore op e expr1).
Proof. by_result. Qed.
Lemma no_ext id expr1 expr2 expr3 expr4 : clean (panLang.ExtCall id expr1 expr2 expr3 expr4).
Proof. by_result. Qed.
Lemma no_trap : clean (routine guestFn_trap_with).
Proof.
 cbn [routine guestFn_trap_with body].
 repeat first [apply through|apply no_store|apply no_ext].
 by_result.
Qed.
Lemma trapped s xs r t : proper s->run (issue trapName xs) s r t->relevant r->False.
Proof.
 intros P A H. destruct (Unpack.direct (Some None) _ _ _ _ _ P A) as
 (h&z&(vs&F&(p&loc&ret0&L&[G _]&_))&K). rewrite (trap_lookup _ _ _ _ L) in G.
 destruct K as [(v&->&_)|(Y&->&_)].
 - exact (trap_no_value _ _ _ G).
 - destruct z as [[]|];try contradiction. cbn [relevant] in H;subst.
   exact (no_trap _ _ _ G).
Qed.
Lemma pass e xs s r t : proper s->run (If e (issue trapName xs) Skip) s r t ->
 relevant r ->r=None /\ t=s.
Proof.
 intros P A H. destruct (FrameFields.fork _ _ _ _ _ _ A) as (w&_&U);destruct (negb _).
 - exfalso;exact (trapped _ _ _ _ P U H).
 - exact (LoopCases.skip _ _ _ U).
Qed.
Lemma guarded e xs q s r t : proper s->run (Seq (If e (issue trapName xs) Skip) q) s r t ->
 relevant r->run q s r t.
Proof.
 intros P A H. destruct (Unpack.separate _ _ _ _ _ A) as [[W B]|(h&B&C)].
 - contradiction (W (proj1 (pass _ _ _ _ _ P B H))).
 - destruct (pass _ _ _ _ _ P B Logic.I) as [_ ->];exact C.
Qed.
