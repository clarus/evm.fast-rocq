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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Triple.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Quartet Buffer FrameCode FrameFields StoreFour PolyCode PaintCode PaintWord.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData FrameFields Buffer.
Implicit Types (x y c d:word 64) (i j k n:N) (copy wide:bool).
Import PaintCode.

Definition set_up a n := area a n /\ n+32<2^64.
Definition limit a n s := exists i, i<=n /\ keep a n i s.
Definition in_bounds b k a n := PaintWord.part b k a n /\ n+32<2^64.
Lemma whole a n : set_up a n->in_bounds a n a n.
Proof. intros [A B]. split;[split;[exact A|split;lia]|exact B]. Qed.
Section Region.
Variable base :word 64.
Variable width:N.
Definition ended a n s r t := r=None /\ delta base width s t /\ limit a n t.
Lemma test a n i k s : in_bounds base width a n ->keep a n i s->i<=n ->k<=32->
 Contract.test s (cond k) (i+k<=?n).
Proof.
 intros [_ H] [_ [L X]] A B. unfold cond. destruct (k=?1) eqn:K.
 - apply N.eqb_eq in K;subst k. replace (i+1<=?n) with (i<?n)
   by (destruct (i+1<=?n) eqn:P,(i<?n) eqn:U;try reflexivity;
       rewrite ?N.ltb_lt,?N.ltb_ge in U;rewrite ?N.leb_le,?N.leb_gt in P;lia).
   apply WordData.lower;auto;lia.
 - apply WordData.atleast;[exact L|apply add_n;[exact X|apply lit_ok]|lia|lia].
Qed.
Lemma many copy wide ks k a n s r t : in_bounds base width a n->limit a n s->1<=k<=32->
 List.Forall (fun j=>j<k) ks->run (pass copy wide ks k) s r t->ended a n s r t.
Proof.
 intros A (i&B&X) K H.
 remember (n-i) as m eqn:J;revert i s J B X.
 induction m as [m IH] using (well_founded_induction N.lt_wf_0).
 intros i s J B X E. pose proof (test a n i k s A X B (proj2 K)) as T.
 destruct (i+k<=?n) eqn:F.
 - apply N.leb_le in F.
   destruct (LoopCases.enter _ _ _ _ _ T E) as (z&u&D&Y).
   destruct (PaintWord.sweep base width copy wide ks k (dec_clock s) a n i _ _ (proj1 A) X F H D) as [-> [P Q]].
   destruct (IH (n-(i+k)) ltac:(lia) (i+k) u eq_refl F Q Y) as [R [U V0]].
   split;[exact R|split;[exact (PaintCode.join base width s u t P U)|exact V0]].
 - destruct (LoopCases.leave _ _ _ _ _ T E) as [-> ->]. split;[reflexivity|split;[apply PaintCode.nil|exists i;auto]].
Qed.
Definition stage a n p := forall s r t, limit a n s->run p s r t->ended a n s r t.
Lemma two a n p q : stage a n p->stage a n q->stage a n (Seq p q).
Proof.
 intros P Q s r t A E.
 destruct (LoopCases.seq _ _ _ _ _ (fun z u D=>proj1 (P s z u A D)) E) as (u&D&F).
 destruct (P s _ _ A D) as [_ [X Y]]. destruct (Q u _ _ Y F) as [Z [U V0]].
 split;[exact Z|split;[exact (PaintCode.join base width s u t X U)|exact V0]].
Qed.
Lemma pair copy a n : in_bounds base width a n->stage a n (choose copy).
Proof.
 intros H s r t C E. destruct (fork _ _ _ _ _ _ E) as (w&_&U). destruct (negb _).
 - refine (two _ _ _ _ _ _ s r t C U).
   + intros g z m B D;eapply many;[exact H|exact B| | |exact D];[lia|repeat constructor].
   + intros g z m B D;eapply many;[exact H|exact B| | |exact D];[lia|repeat constructor].
 - destruct (LoopCases.skip _ _ _ U) as [-> ->]. split;[reflexivity|split;[apply PaintCode.nil|exact C]].
Qed.

End Region.
