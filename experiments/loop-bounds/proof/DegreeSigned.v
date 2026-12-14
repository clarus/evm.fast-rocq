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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode.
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
Import Leading.
Implicit Types (gate:N) (quot:word 64).
Import EuclidCode.

Definition all (f:N->bool) := forallb (fun idx=>f (N.of_nat idx)) (List.seq 0 14).
Lemma use f i : all f=true->i<=13 ->f i=true.
Proof.
 intros M A. unfold all in M. rewrite forallb_forall in M.
 specialize (M (N.to_nat i) ltac:(apply in_seq;lia));rewrite N2Nat.id in M;exact M.
Qed.
Definition agrees level gate :=
 Bool.eqb (word_cmp NotLess (raw level) (raw gate)) (gate<=?level).
Lemma table : all (fun level=>all (agrees level))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma compared s level gate : has d0 (raw level) s->has d1 (raw gate) s->
 level<=13->gate<=13->Contract.test s test (gate<=?level).
Proof.
 intros A B C D. pose proof (use _ gate (use _ level table C) D) as F.
 unfold agrees in F. apply Bool.eqb_prop in F. rewrite <-F.
 exact (WordData.compare s NotLess _ _ _ _ (var _ _ _ A) (var _ _ _ B)).
Qed.
Lemma halted s gate : has d1 (raw gate) s->gate<=13->Contract.test s stop (gate<=?1).
Proof.
 intros A H. change (Contract.test s (Cmp NotLess (lit 0) (ref d1)) (gate<=?1)).
 pose proof (use _ gate (use _ 1 table ltac:(lia)) H) as F.
 unfold agrees in F;apply Bool.eqb_prop in F;rewrite <-F.
 exact (WordData.compare s NotLess _ _ _ _ (lit_ok s 0) (var _ _ _ A)).
Qed.
Lemma on s e (b0:bool) : Contract.test s e b0->enabled e s->b0=true.
Proof.
 intros X (w&W0&T&Z). destruct b0;[reflexivity|]. unfold Contract.test in X. rewrite X in W0.
 injection W0 as <-;discriminate T.
Qed.
Lemma off s e (b0:bool) : Contract.test s e b0->eval s e=Some (V (W 0))->b0=false.
Proof. intros X H;destruct b0;[unfold Contract.test in X;rewrite X in H;discriminate|reflexivity]. Qed.
Lemma offset s level gate :has d0 (raw level) s->has d1 (raw gate) s->
 2<=gate<=level->level<=13->gives s diff (W (level-gate)).
Proof.
 intros D G A B. rewrite previous in D,G by lia.
 replace (level-gate) with (level-1-(gate-1)) by lia.
 exact (WordData.sub_n _ _ _ _ _ (var _ _ _ D) (var _ _ _ G) ltac:(lia) ltac:(lia)).
Qed.
