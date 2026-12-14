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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Classify.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).

Lemma pair p q s t : run (Seq p q) s None t->exists u,run p s None u /\ run q u None t.
Proof. intros A. destruct (separate _ _ _ _ _ A) as [[B _]|E];[contradiction|exact E]. Qed.
Lemma stopping s t : run stop s None t -> has go (W 0) t.
Proof.
 intros A. destruct (pair _ _ _ _ A) as (u&_&B).
 destruct (pair _ _ _ _ B) as (h&_&C).
 destruct (LoopCases.set _ _ _ _ _ _ (lit_ok h 0) C) as [_ ->];apply WordData.local.
Qed.
Definition progress J s k t := has go (W 0) t \/ strict J s k t.
Lemma end_step J s k t : laws J->proper s->J (image s) k->
 run finalize s None t ->progress J s k t.
Proof.
 intros M P I A. destruct (pair _ _ _ _ A) as (u&Y&B).
 destruct (LoopCases.skip _ _ _ Y) as [_ ->].
 destruct (pair _ _ _ _ B) as (h&C&E).
 destruct (regular _ _ _ _ P C) as (vs&v&Q&V&->).
 injection Q as <-.
 destruct (epilogue_ok _ M s k v P I V) as (n&N&T).
 destruct (equal_case _ _ _ _ _ _ E) as [[_ H]|(w&F&D&H)].
 - left;apply (stopping _ _ H).
 - assert (G:subframe (image (set_locals (locals s) v))) by
    (exists w;split;[exact (cell_read _ _ _ _ F)|exact D]).
   destruct (handled J finish subframe (set_locals (locals s) v) n [] (strlit "err2") t
     (finish_ok _ M) (exception_ok _ M) (FrameCall.after _ _ _ _ P V) N G H)
     as [(l&L&Z) _]. right. exists l;split;[exact L|lia].
Qed.
Theorem transition J s k t r : laws J->proper s->J (image s) k->
 run step s r t -> onward r=true->progress J s k t.
Proof.
 intros M P I A O. pose proof (NoContinue.forwarded FrameCode.step _ _ _ eq_refl A O) as ->.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) A) as (h&B&->).
 destruct (pair _ _ _ _ B) as (u&C&D).
 destruct (Classify.reduce J (set_var done (V (W 0)) s) k u M P I (WordData.local _ _ _) C)
    as [[T E]|[T E]].
 - change (image u=image s) in E. rewrite <-E in I.
   pose proof (one_test _ _ _ _ _ _ T D) as D0.
   destruct (end_step _ _ _ _ M (outcome_ok _ _ _ _ (P:proper (set_var done (V (W 0)) s)) C) I D0)
      as [F|F];[left;apply save;[vm_compute;discriminate|exact F]|right;exact F].
 - pose proof (zero_test _ _ _ _ _ _ T D) as Z.
   destruct (LoopCases.skip _ _ _ Z) as [_ ->]. right;exact E.
Qed.
