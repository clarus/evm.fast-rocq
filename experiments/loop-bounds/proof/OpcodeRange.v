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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances DigitMemory HeapRoom .
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact LoadTemp PushData .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
Import FrameCode FrameFields FrameCall FrameContract.
Implicit Types (b k n:N).
Import Grade.
Implicit Types (l:Level).
Import GradeRules GradeInvoke.
From Candidate Require Import FeeTable.
Import GradeTable.
Implicit Types (D:grades).
Import GradeTable DispatchMap.
From Candidate Require Import RollOption.
From Candidate.Round Require Import LayerBound.
Implicit Types (Q:World->list Pair->Prop).
Import FrameChain Grade GradeTable.
Import LongGrade.
Import FrameStore FrameFields WordData.
Implicit Types (a:word 64) (i j:N) (fs:list Pair).
Import BorrowTemp MarkBack.
Implicit Types (e expr arg:exp 64).
Import LoadTemp.
Import PushData GradeTable Grade.
Implicit Types (lo hi:N).

Definition code:=strlit "op".
Definition ordinary D (name:funname) (xs:list (exp 64)) :=
 match xs with
 | [panLang.Const w]=>if (bool_decide (name=push) && (w2n w<=?32))%bool
      then Some Charged else GradeTable.lookup D name xs
 | _=>GradeTable.lookup D name xs end.
Lemma known J D :checks J->GradeTable.sound J D->PushData.proved J->GradeCheck.valid J (ordinary D).
Proof.
 intros C M P name xs a K. pose proof (GradeTable.ok _ _ C M) as T.
 unfold ordinary in K. destruct xs as [|e [|p xs]];try exact (T _ _ _ K).
 destruct e as [w| | | | | | | | | | | | | | |];try exact (T _ _ _ K).
 destruct (_ && _)%bool eqn:B;[|exact (T _ _ _ K)]. apply Bool.andb_true_iff in B as [A H].
 apply bool_decide_spec in A;subst name;apply N.leb_le in H. injection K as <-.
 intros s vs V0;injection V0 as <-;rewrite <- (id_n w);exact (P _ H). destruct e;exact (T _ _ _ K).
Qed.
Definition section J lo hi p :=forall s i k r t,proper s->has code (W i) s->lo<=i<hi->
 has_level J Open k (image s)->run p s r t->post J Terminal Closed k r (image t).
Lemma direct J lo hi p D:GradeCheck.valid J (ordinary D)->
 GradeCheck.walk (ordinary D) Terminal p Open=Some Closed->section J lo hi p.
Proof. intros M C s i k r t P X L I E;exact (GradeCheck.correct _ _ _ M _ _ _ C _ _ _ _ P I E). Qed.
Lemma split_at J lo hi (d:N) p q: hi<=2^64->d<2^64->section J lo d p->section J d hi q->
 section J lo hi (Seq (If (Cmp Lower (ref code) (lit d)) p Skip) q).
Proof.
 intros H B M A s i k r t C X L I E.
 pose proof (WordData.lower _ _ _ _ _ (WordData.var _ _ _ X) (lit_ok s d) ltac:(lia) B) as U.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W0 F]|(u&F&K)];
 pose proof (Unpack.choice _ _ _ _ _ _ _ U F) as Y;destruct (i<?d) eqn:T.
 - apply N.ltb_lt in T. exact (M _ _ _ _ _ C X ltac:(lia) I Y).
 - contradiction (W0 (proj1 (LoopCases.skip _ _ _ Y))).
 - apply N.ltb_lt in T. destruct (M _ _ _ _ _ C X ltac:(lia) I Y) as (n&_&V0);contradiction.
 - apply N.ltb_ge in T. destruct (LoopCases.skip _ _ _ Y) as [_ ->].
   exact (A _ _ _ _ _ C X ltac:(lia) I K).
Qed.
Definition invoke f (d:N) := Seq (issue f [Op Sub [ref code;lit d]]) (panLang.Return (lit 0)).
Definition bounded J f n l:=forall i,i<=n->callee J f [V (W i)] l.
Lemma call J lo hi f (d:N) n l :bounded J f n l->can_weaken l Terminal=true->
 d<=lo->hi<=2^64->hi<=d+n+1->section J lo hi (invoke f d).
Proof.
 intros A B K H T s i k r t P X L I E.
 pose proof (sub_n _ _ _ _ _ (WordData.var _ _ _ X) (lit_ok s d) ltac:(lia) ltac:(lia)) as D0.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W0 F]|(u&F&G)].
 - destruct (Unpack.direct (Some None) _ _ _ _ _ P F) as (u&z&(vs&R&M)&[(v&->&[Z _])|(Z&<-&->)]).
   + contradiction.
   + cbn [OPT_MMAP] in R;unfold gives in D0;rewrite D0 in R;injection R as <-.
     pose proof (Grade.call _ Open l l _ _ _ _ _ _ (A (i-d) ltac:(lia)) eq_refl P I M) as U.
     destruct r as [[]|];try contradiction;exact U.
 - destruct (FrameCall.regular _ _ _ _ P F) as (vs&u1&R&(v&M)&->).
   cbn [OPT_MMAP] in R;unfold gives in D0;rewrite D0 in R;injection R as <-.
   pose proof (Grade.call _ Open l l _ _ _ _ _ _ (A (i-d) ltac:(lia)) eq_refl P I M) as U.
   destruct (Unpack.leave _ _ _ _ G) as (x&_&->&->).
   exact (Grade.imply _ _ _ _ _ B U).
Qed.
