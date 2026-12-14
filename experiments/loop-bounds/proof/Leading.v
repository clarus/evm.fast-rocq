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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit Stream Syntax Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop.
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
Import FrameFields Quartet Buffer ByteView WordData.
Implicit Types (i j k len high level low count:N) (big:bool).
Import Degree CellVars.
Import Degree CellVars WordData.
Import CellCall WordData.
Implicit Types (off db:N) (coef:v 64).
Import Degree CellVars CellCall Quartet WordData.
Implicit Types (lead linv:v 64).

Definition key m a level := code4 m (loc a (level-1)).
Definition top m a level := read m (loc a (level-1)).
Definition update lead linv old new :=
 exists coef,LocalCall.value CellCall.mul [old;linv] coef /\ SubCode.difference coef old lead new.
Lemma unique lead linv old new other : update lead linv old new->update lead linv old other->new=other.
Proof.
 intros (v1&M&N0) (v2&K&T). rewrite (LocalCall.unique _ _ _ _ pure_fq_mul M K) in N0.
 exact (SubCode.unique _ _ _ _ _ N0 T).
Qed.
Definition output n big a level :=
 if classical_dec (empty n big a (level-1)) then None else Some (key n a level).
Definition relation a big lead linv level : Segment.Graph := fun prev next =>
 exists m n,0<level<=13 /\ key m a level=prev /\
   update lead linv (top m a level) (top n a level) /\ output n big a level=next.
Lemma outputs m n big a level : full a ->0<level<=13 ->top m a level=top n a level ->
 output m big a level=output n big a level.
Proof.
 intros A B H. unfold output. pose proof (Degree.same m n big a (level-1) A ltac:(lia) H).
 destruct (classical_dec _),(classical_dec _);try tauto.
 exact (f_equal (@Some N) (ByteView.hash_eq _ _ _ H)).
Qed.
Theorem single a big lead linv : full a->forall level,Segment.single (relation a big lead linv level).
Proof.
 intros A level prev v1 v2 (m&n&B&<-&H&<-)(m1&n1&_&K&T&<-).
 pose proof (Quartet.decode _ _ _ _ K) as D. fold (top m1 a level) (top m a level) in D.
 rewrite D in T. exact (outputs _ _ _ _ _ A B (unique _ _ _ _ _ H T)).
Qed.
Lemma no_rise a m n big level low :
 full a->deg m big a level->SubLoop.prefix a level m n->deg n big a low->low<=level.
Proof.
 intros A [B [C _]] D G. apply (Degree.upper _ _ _ _ _ _ G).
 intros i I. apply (proj2 (Degree.same n m big a i A (proj2 I)
  (SubLoop.untouched _ _ _ _ _ A (proj1 I) (proj2 I) D))).
 apply C,I.
Qed.
Theorem link a big lead linv m n level low :
 full a->0<level->deg m big a level->SubLoop.prefix a level m n->
 update lead linv (top m a level) (top n a level)->deg n big a low->
 (low<level /\ relation a big lead linv level (key m a level) None) \/
 (low=level /\ relation a big lead linv level (key m a level) (Some (key n a low))).
Proof.
 intros A L D P U G. pose proof (no_rise _ _ _ _ _ _ A D P G) as B.
 pose proof (proj1 D) as C. pose proof (Degree.fall _ _ _ _ _ _ G B L C) as F.
 destruct (N.eq_dec low level) as [-> | H].
 - right;split;[reflexivity|exists m,n]. split;[lia|split;[reflexivity|split;[exact U|]]].
   unfold output. destruct (classical_dec _) as [X|];[pose proof (proj2 F X);lia|reflexivity].
 - left;split;[lia|exists m,n]. split;[lia|split;[reflexivity|split;[exact U|]]].
   unfold output. destruct (classical_dec _);[reflexivity|contradiction (proj1 F ltac:(lia))].
Qed.
