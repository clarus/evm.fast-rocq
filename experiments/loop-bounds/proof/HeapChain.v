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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit HeaderReturn ScratchArena HeapRoom.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall Trap Scratch Workspace HeapExact EuclidCode.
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
Import Workspace.
Implicit Types (buf:Pool).
Import HeapExact EuclidCode.

Definition grow a := next a 416.
Definition layout a :=
 pool a (grow a) (grow (grow a)) (grow (grow (grow a)))
  (grow (grow (grow (grow a)))) (grow (grow (grow (grow (grow a))))).
Lemma formula a : w2n a+423<2^64 -> w2n a mod 8=0 ->
 w2n (grow a)=w2n a+416 /\ w2n (grow a) mod 8=0.
Proof.
 intros A B. unfold grow,next,HeapRoom.rounded;rewrite w2n_align.
 change (2^3) with 8.
 rewrite after_add;[|change (w2n (word_add (W 416) (W 7))) with 423;unfold ReachGuard.last;lia].
 change (w2n (word_add (W 416) (W 7))) with 423;lia.
Qed.
Local Opaque grow.
Lemma fits a b c d x y : w2n a <33806089704 ->w2n a mod 8=0 ->
 w2n b=w2n a+416->w2n b mod 8=0->w2n c=w2n b+416->w2n c mod 8=0->
 w2n d=w2n c+416->w2n d mod 8=0->w2n x=w2n d+416->w2n x mod 8=0->
 w2n y=w2n x+416->w2n y mod 8=0->safe (pool a b c d x y).
Proof.
 intros. unfold safe,LongDivision.geometry,auxiliary,clear_of,full,area,Buffer.separate.
 cbn [ra rb sa sb qc work]. repeat split;try assumption;
   repeat match goal with H: _ mod 8=0 |- _=>clear H end;lia.
Qed.
Lemma safe_from a : ordinaryDomain a ->safe (layout a).
Proof.
 intros X. pose proof (Mapped.region a X) as H. unfold Mapped.hi in H.
 pose proof (HeapExact.aligned a X) as L.
 destruct (formula a ltac:(lia) L) as [A B].
 destruct (formula (grow a) ltac:(lia) B) as [C D].
 destruct (formula (grow (grow a)) ltac:(lia) D) as [E F].
 destruct (formula (grow (grow (grow a))) ltac:(lia) F) as [G J].
 destruct (formula (grow (grow (grow (grow a)))) ltac:(lia) J) as [M N0].
 exact (fits a _ _ _ _ _ ltac:(lia) L A B C D E F G J M N0).
Qed.
Local Transparent grow.
Definition alloc key p := DecCall key One HeapExact.addr [lit 416] p.
Definition six p := alloc r0 (alloc r1 (alloc s0 (alloc s1 (alloc quo (alloc tmp p))))).
Definition started a s := pointers (layout a) s.
Lemma placed s a : heap s a->forall v t,
 proper s->from s HeapExact.addr [V (W 416)] (Some (panSem.Return v)) t ->
 v=V a /\ heap t (grow a).
Proof. intros H v t C F. exact (HeapExact.known _ _ _ _ _ C H F). Qed.
