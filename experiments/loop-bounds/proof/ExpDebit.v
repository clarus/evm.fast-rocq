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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex Length256 BitCount.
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
Import GradeTable.

Definition nb := strlit "nb".
Definition total := Op Add [lit 10;Panop Mul [lit 50;ref nb]].
Definition price w := word_add (W 10) (word_mul (W 50) w).
Lemma read_fee s w : has nb w s ->gives s total (price w).
Proof.
 intros H. apply WordData.add;[reflexivity|]. unfold gives. cbn [eval lit ref OPT_MMAP]. unfold has in H.
 rewrite H;reflexivity.
Qed.
Lemma numeric w : w2n w<=32 -> w2n (price w)=10+50*w2n w.
Proof.
 intros H. unfold price,word_add,word_mul,W.
 rewrite !w2n_n2w. change (dimword 64) with (2^64). repeat rewrite N.mod_small by lia. reflexivity.
Qed.
Lemma positive w : w2n w<=32 -> 10<=w2n (price w)<=1610 /\ cost (price w)=Charged.
Proof.
 intro H. unfold cost. rewrite numeric by exact H.
 split;[lia|]. destruct (_=?0) eqn:B;[apply N.eqb_eq in B;lia|reflexivity].
Qed.
Definition bill := issue charge [total].
Lemma pays J s w k r t : checks J->proper s->has nb w s->w2n w<=32->
 has_level J Open k (image s)->run bill s r t->
 post J Charged Charged k r (image t).
Proof.
 intros C P A G I E.
 destruct (Unpack.direct (Some None) charge [total] _ _ _ P E) as (u&z&(vs&V0&F)&H).
 cbn [OPT_MMAP] in V0. pose proof (read_fee _ _ A) as B. unfold gives in B. rewrite B in V0.
 injection V0 as <-. specialize (C (price w)). rewrite (proj2 (positive _ G)) in C.
 pose proof (Grade.call J Open Charged Charged _ _ _ _ _ _ C eq_refl P I F) as N.
 destruct H as [(v&->&[-> ->])|(Z&->&->)];[exact N|destruct z as [[]|];try contradiction;exact N].
Qed.
Theorem length_and_debit J p :
 checks J->specification J Length256.bytes Open->ensures J Charged p Charged Closed->
 ensures J Charged
  (DecCall nb One Length256.bytes [ref (strlit "exponent")] (Seq bill p)) Open Closed.
Proof.
 intros C B M s k r t P I E.
 destruct (binding_run _ _ _ _ _ _ _ _ P E) as (u&z&(vs&V0&F)&H).
 pose proof (Grade.call J Open Open Open _ _ _ _ _ _ (B vs) eq_refl P I F) as N.
 destruct H as [(v&h&->&_&K&->)|(Z&->&->)].
 - destruct (Length256.byte_size _ _ _ _ P F) as (w&->&W0).
   set (s0:=Meter.later s nb (V w) u) in *.
   assert (R:proper s0) by exact (from_end _ _ _ _ _ P F).
   assert (L:has nb w s0) by apply WordData.local.
   destruct (Unpack.separate _ _ _ _ _ K) as [[A X]|(u1&X&Y)].
   + pose proof (pays _ _ _ _ _ _ C R L W0 N X) as T.
     destruct r;[exact T|contradiction].
   + exact (M _ _ _ _ (outcome_ok _ _ _ _ R X) (pays _ _ _ _ _ _ C R L W0 N X) Y).
 - destruct z as [[]|];try contradiction;exact N.
Qed.
