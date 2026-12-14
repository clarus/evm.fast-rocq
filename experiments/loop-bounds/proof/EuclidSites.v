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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population InnerTrace Workspace AuxWrite AuxLoop Rotate OuterCore OuterBegin OuterTrace Lexical LexicalScan LexicalPlan HeapExact HeapChain.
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
Import EuclidCode Degree Leading.
Import LongDivision.
Import EuclidCode LongDivision.

Definition sites := [(outer,13);(EuclidCode.inner,InnerTrace.cap);(aux_loop,13)].
Lemma covered : LexicalPlan.complete sites (routine guestFn_fq12_inv)=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma cap_outer : Allowances.cap sites outer=Some 13.
Proof. vm_cast_no_check (eq_refl (Some 13)). Qed.
Lemma cap_inner : Allowances.cap sites EuclidCode.inner=Some InnerTrace.cap.
Proof. vm_cast_no_check (eq_refl (Some InnerTrace.cap)). Qed.
Lemma cap_aux : Allowances.cap sites aux_loop=Some 13.
Proof. vm_cast_no_check (eq_refl (Some 13)). Qed.
Lemma inner_quiet : Lexical.unused sites inner_body=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma aux_quiet : Lexical.unused sites aux=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma rule e p s count :
 Allowances.cap sites (While e p)=Some count ->Lexical.unused sites p=true->
 (live (While e p) s->forall fuel,tally fuel e p Population.single s<=count)->
 Lexical.scan sites (While e p) s.
Proof.
 intros M A H L. split.
 - intros n J;rewrite M in J;injection J as <-;apply H,L.
 - intros;apply Lexical.quiet,A.
Qed.
Lemma aux_bound buf s : safe buf->AuxLoop.entry buf s->Lexical.scan sites aux_loop s.
Proof. intros A B. exact (rule _ _ _ _ cap_aux aux_quiet (fun _=>AuxLoop.tally_one _ _ A B)). Qed.
Lemma inner_bound buf gate s : safe buf ->2<=gate<=13->OuterCore.ready buf gate s->
 proper s ->Lexical.scan sites EuclidCode.inner s.
Proof.
 intros A B H C. apply (rule _ _ _ _ cap_inner inner_quiet).
 intros [_ [_ (r&t&E)]]. exact (proj2 (proj2 (proj2 (OuterCore.inner _ _ _ _ _ A B H C E)))).
Qed.
