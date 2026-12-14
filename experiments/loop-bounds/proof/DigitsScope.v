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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow LastDigit DigitLength DigitStore DigitOut DigitMemory DivideCode DivideData .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr LocalKind DigitsArea .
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

Definition helpers:=[strlit "nlz32";strlit "div64by32";strlit "digits_len";strlit "digits_to_u256"].
Lemma order :WorldFlow.order eq.
Proof. constructor;intros;congruence. Qed.
Lemma helpers_ok :WorldFlow.valid eq helpers.
Proof.
 assert (M:WorldFlow.valid eq []) by (intros f H;discriminate H).
 change (WorldFlow.valid eq (WorldFlow.extend [] (List.rev helpers))).
 refine (WorldFlow.checked eq order [] (List.rev helpers) M _). vm_cast_no_check (eq_refl true).
Qed.
Lemma same f vs s v t:HeapTest.marked helpers f=true->proper s->
 from s f vs (Some (panSem.Return v)) t->image s=image t.
Proof.
 intros M A (p&l&ret0&F&E&_).
 exact (helpers_ok _ M _ _ _ _ F (Meter.entry s l) _ _ A (proj1 E)).
Qed.
Lemma neutral base L p:WorldFlow.inspect helpers p=true->clean base L p.
Proof.
 intros H s r t Y C I E R. pose proof (WorldFlow.proof eq order _ helpers_ok _ H _ _ _ C (proj1 E) R) as A.
 unfold image in A;injection A as B D;split;[congruence|rewrite D;apply Buffer.same].
Qed.
Definition remember key sh L:Context:=(key,typed sh)::L.
Lemma scope base L key sh e p :fresh L key=true ->clean base (remember key sh L) p->
 clean base L (Dec key sh e p).
Proof.
 intros A M s r t Y C I E R. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&X&B&F&->).
 refine (M (set_var key v s) _ _ Y C (DigitsArea.add _ _ _ _ _ _ (local _ _ _ _ _ A I)) F R).
 exists v;split;[apply CellVars.put|exact B].
Qed.
Lemma ignore base L key sh e p :fresh L key=true ->clean base L p->
 clean base L (Dec key sh e p).
Proof.
 intros A M s r t Y C I E R. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&X&B&F&->).
 exact (M (set_var key v s) _ _ Y C (local _ _ _ _ _ A I) F R).
Qed.
Lemma choose base L e p q :clean base L p->clean base L q->clean base L (If e p q).
Proof.
 intros A B s r t Y C I E R. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&H).
 destruct (negb _);[exact (A _ _ _ Y C I H R)|exact (B _ _ _ Y C I H R)].
Qed.
Lemma bind base L key sh f xs p :fresh L key=true->HeapTest.marked helpers f=true->
 clean base (remember key sh L) p->clean base L (DecCall key sh f xs p).
Proof.
 intros A B M s r t Y C I E R. destruct (binding_run _ _ _ _ _ _ _ _ C E)
   as (u&z&(vs&_&F)&[(v&h&->&X&K&->)|(S&->&_)]).
 - pose proof (same _ _ _ _ _ B C F) as D. unfold image in D;injection D as G J.
   assert (I0:state_of base L (set_locals (locals s) u)).
   { split;[unfold DigitMemory.anchor;cbn [set_locals globals];rewrite <-G;exact (proj1 I)|].
     intros y fact H. destruct fact;exact (proj2 I y _ H). }
   pose proof (M (Meter.later s key v u) _ _ Y (from_end _ _ _ _ _ C F)
    (DigitsArea.add _ _ _ key (typed sh) (ex_intro _ v (conj (CellVars.put _ _ _) X)) (local _ _ _ _ _ A I0)) K R) as T.
   change (patch base s h). unfold patch;rewrite G,J;exact T.
 - destruct z as [[]|];contradiction.
Qed.
