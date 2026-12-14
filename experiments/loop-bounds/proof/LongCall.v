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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow LastDigit DigitLength DigitStore DigitOut DigitMemory DivideCode DivideData ZeroProduct ZeroCalls MoreCode DigitCall .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr LocalKind DigitsArea DigitsScope DigitsWrite DigitsLoop DigitsDown DigitsCheck DigitsEmit LowerWrite DigitsTail DigitsRun BorrowWrite SpineWrite LongOp .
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
Import Completion WordData FrameFields.
Implicit Types (key other:varname) (e expr arg:exp 64) (i j k len:N) (f:funname).
Implicit Types (base:word 64) (size count digit:N).
Import DigitsArea.
Implicit Types (L:Context).
Import DigitsScope WordData.
Import DigitsWrite.
Import DigitsLoop.
Import DigitsDown.
Import DigitsCheck.
Implicit Types (value resultv:panSem.v 64).
Import DigitsEmit.
Import DigitsTail.
Import DigitsRun.
Import LongOp.

Lemma emit base key L e expr i p :gives_word base L e (plus base i)->i+56<640->
 safe base key L p->safe base key L (Seq (FrameCode.issue DigitOut.name [e;expr]) p).
Proof.
 intros A B M s v t Y C I N E. destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (h&G&J).
 destruct (FrameCall.regular _ _ _ _ C G) as (vs&u&R&(x&F)&->).
 specialize (A _ I);unfold gives in A. cbn [OPT_MMAP] in R;rewrite A in R.
 destruct (eval s expr) as [z|];[|discriminate R];injection R as <-.
 pose proof (proj1 (DigitsEmit.written _ _ _ _ _ _ Y B (proj1 I) C F)) as K.
 exact (DigitsArea.join _ s u t K (M _ _ _ Y (outcome_ok _ _ _ _ C G) (carry _ _ _ _ I K) N J)).
Qed.
Lemma store base key L other i j k p :gives_word base L (ref other) (plus base i)->i+j<640->
 safe base key L p->safe base key L (Seq (SpineWrite.put other j (lit k)) p).
Proof.
 intros A B M s v t Y C I N E. destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (h&G&J).
 pose proof (DigitsWrite.write _ _ _ _ _ B (plus_offset _ _ _ _ _ A) (constant _ _ (W k)) _ _ _ Y C I G Logic.I) as K.
 destruct (SpineWrite.store other j _ _ _ _ _ _ C (A _ I) (lit_ok s k) G) as (_&_&X&_).
 refine (DigitsArea.join _ _ _ _ K (M _ _ _ Y (outcome_ok _ _ _ _ C G) _ _ J)).
 - split;[unfold DigitMemory.anchor;rewrite (proj1 K);exact (proj1 I)|].
   intros y fact H. specialize (proj2 I y _ H) as D. destruct fact;cbn [DigitsArea.holds] in *.
   + unfold has;rewrite X;exact D.
   + unfold LocalKind.held,CellVars.data;rewrite X;exact D.
 - unfold nonzero;rewrite X;exact N.
Qed.
Lemma charged base key L e k s vs v t :gives_word base L e (plus base 424)->k<=16->
 Buffer.area base 640->proper s->state_of base L s->nonzero key s->
 OPT_MMAP (eval s) [e;lit k;ref key]=Some vs->
 from s DigitsRun.name vs (Some (panSem.Return v)) t->patch base s t.
Proof.
 intros A B Y C I N R F. specialize (A _ I);unfold gives in A. cbn [OPT_MMAP] in R;rewrite A in R.
 unfold nonzero in N;cbn [eval lit ref] in R. destruct (FLOOKUP (locals s) key) as [z|];[|discriminate R].
 injection R as <-. exact (DigitsRun.effect _ _ _ _ z _ _ Y (proj1 I) C B ltac:(congruence) F).
Qed.
Lemma final base key L e k :gives_word base L e (plus base 424)->k<=16->
 safe base key L (Call None DigitsRun.name [e;lit k;ref key]).
Proof.
 intros A B s v t Y C I N E. destruct (Unpack.direct None _ _ _ _ _ C E)
   as (u&z&(vs&R&F)&[(w&->&K)|(X&H&_)]).
 - destruct K as [_ ->];exact (charged _ _ _ _ _ _ _ _ _ A B Y C I N R F).
 - subst z;contradiction.
Qed.
Lemma done base key L other sh e k p :gives_word base L e (plus base 424)->k<=16->
 WorldFlow.inspect DigitsScope.helpers p=true->
 safe base key L (DecCall other sh DigitsRun.name [e;lit k;ref key] p).
Proof.
 intros A B X s v t Y C I N E.
 destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&z&u&h&R&F&_&J&->).
 pose proof (charged _ _ _ _ _ _ _ _ _ A B Y C I N R F) as K.
 refine (DigitsArea.join _ s u h K (DigitsScope.neutral _ [] _ X (Meter.later s other z u) _ _ Y (from_end _ _ _ _ _ C F) _ J Logic.I)).
 split;[exact (proj1 (carry _ _ _ _ I K))|intros y d0 H;contradiction].
Qed.
