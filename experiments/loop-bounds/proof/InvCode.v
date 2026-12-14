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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned LongDivision Recount InnerWrite InnerStep Seen Successor Population InnerTrace Workspace AuxWrite AuxLoop Rotate OuterCore OuterBegin OuterTrace Lexical LexicalScan LexicalPlan HeapExact HeapChain EuclidSites EuclidReach.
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

Definition owner := routine guestFn_fq12_inv.
Fixpoint peel (depth:nat) p := match depth with
 | O=>p
 | Datatypes.S tail0=>match p with DecCall _ _ _ _ q|Seq _ q=>peel tail0 q|_=>Skip end
 end.
Definition suffix := peel 17 owner.
Definition mark p := DecCall (strlit "mark") One (strlit "heap_mark") [] p.
Definition clear key := FrameCode.issue (strlit "memzero") [ref key;lit 416].
Definition quad (x0 y0 c0 d0:N) := panLang.RStruct [lit x0;lit y0;lit c0;lit d0].
Definition first := Store (ref r0)
 (quad 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255).
Definition unit := quad 15230403791020821917 754611498739239741 7381016538464732716 1011752739694698287.
Definition head := [
 Store (Op Add [ref r0;lit 192])
   (quad 10102850021236865696 15026249742141879542 2169086236411634456 2710440286313254821);
 Store (Op Add [ref r0;lit 384]) unit;
 clear r1;
 FrameCode.issue (strlit "memcpy") [ref r1;ref (strlit "a");lit 384];
 clear s0;
 clear s1;
 Store (ref s1) unit].
Definition prepare := Seq (clear r0) (Seq first (List.fold_right Seq (Seq outer suffix) head)).
Lemma code : owner=mark (six prepare).
Proof. reflexivity. Qed.
Lemma last_quiet : Lexical.unused sites suffix=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Definition basic p := match p with
 | Store _ _ | Call (Some (None,None)) _ _ =>true
 | _=>false end.
Lemma keep s p t : basic p=true->proper s->Completion.run p s None t->locals t=locals s.
Proof.
 destruct p as [| | | |e f| | | | | | | |k name args| | | | | | | |];try discriminate.
 - intros _ _ [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s e) as [[[w]| | ]|];try discriminate E.
   destruct (eval s f) as [v|];[|discriminate E].
   destruct (mem_stores _ _ _ _) as [m|];[injection E as <-;reflexivity|discriminate E].
 - destruct k as [[[[kind key]|] [h0|]]|];try discriminate.
   intros _ C H. destruct (Unpack.direct (Some None) _ _ _ _ _ C H) as (u&z&_&[(v&_&[_ ->])|(Y&F&_)]);
   [reflexivity|subst;contradiction].
Qed.
Lemma after buf ps s : List.Forall (fun p=>basic p=true) ps ->
 safe buf->pointers buf s->proper s->
 Lexical.scan sites (List.fold_right Seq (Seq outer suffix) ps) s.
Proof.
 intros M A. revert s. induction M as [|p ps X L IH];intros s P C.
 - split;[apply EuclidReach.loop;[exists buf;auto|exact C]|intros;apply Lexical.quiet,last_quiet].
 - split.
   + apply Lexical.quiet. destruct p as [| | | | | | | | | | | |k name args| | | | | | | |];try discriminate;try reflexivity.
     destruct k as [[[[kind key]|] [h0|]]|];try discriminate;reflexivity.
   + intros t E. exact (IH t (Workspace.passed _ _ _ (keep _ _ _ X C E) P) (outcome_ok _ _ _ _ C E)).
Qed.
