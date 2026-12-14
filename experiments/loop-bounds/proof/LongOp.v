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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr LocalKind DigitsArea DigitsScope DigitsWrite DigitsLoop DigitsDown DigitsCheck DigitsEmit LowerWrite DigitsTail DigitsRun BorrowWrite .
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

Definition basic:=[strlit "u256_lt";strlit "u256_add_carry";strlit "mul64x64";
 strlit "u256_mul_full";strlit "udivmod";strlit "digits_to_u256"].
Definition included := WorldFlow.extend WorldFlow.start basic.
Lemma basic_ok :WorldFlow.valid eq included.
Proof. exact (WorldFlow.checked eq order _ basic (WorldFlow.initial eq) (eq_refl true <: WorldFlow.verify WorldFlow.start basic=true)). Qed.
Definition nonzero key s := FLOOKUP (locals s) key<>Some ZeroProduct.zero.
Definition safe base key L p :=forall s v t,Buffer.area base 640->proper s->
 state_of base L s->nonzero key s->run p s (Some (panSem.Return v)) t->patch base s t.
Definition protected base p :=forall s v t,Buffer.area base 640->proper s->DigitMemory.anchor base s->
 run p s (Some (panSem.Return v)) t->patch base s t.
Definition all_zero key :exp 64:=Cmp Equal (Op Or [RField 0 (ref key);RField 1 (ref key);RField 2 (ref key);RField 3 (ref key)]) (lit 0).
Lemma test base key e p:safe base key [] p->protected base (Seq (If (all_zero key) (panLang.Return e) Skip) p).
Proof.
 intros M s v t Y C I E. destruct (Unpack.separate _ _ _ _ _ E) as [[W H]|(u&G&J)].
 - exact (DigitsScope.neutral base [] (If (all_zero key) (panLang.Return e) Skip) eq_refl s _ _ Y C (conj I (fun _ _ K=>False_rect _ K)) H Logic.I).
 - destruct (FrameFields.fork _ _ _ _ _ _ G) as (w&B&X).
   destruct (negb _) eqn:T.
   + destruct (Unpack.leave _ _ _ _ X) as (y&_&K&_);discriminate K.
   + destruct (LoopCases.skip _ _ _ X) as [_ ->].
     refine (M _ _ _ Y C (conj I (fun _ _ K=>False_rect _ K)) _ J).
     intros Z. cbn [all_zero eval OPT_MMAP ref] in B. rewrite Z in B.
     change (Some (V (W 1))=Some (V w)) in B. injection B as B.
     change (W 1=w) in B;subst w;discriminate T.
Qed.
Lemma update key other s v :key<>other->nonzero key s->nonzero key (set_var other v s).
Proof.
 unfold nonzero;cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma silent base key L p:WorldFlow.inspect included p=true->safe base key L p.
Proof.
 intros H s v t Y C I N E. pose proof (WorldFlow.proof eq order _ basic_ok _ H _ _ _ C (proj1 E) Logic.I) as A.
 unfold image in A;injection A as B D;split;[congruence|rewrite D;apply Buffer.same].
Qed.


Definition exits p:=forall s t,proper s->run p s None t->False.
Lemma call_exit f xs:exits (Call None f xs).
Proof. intros s t C E;exact (DigitCall.tail _ _ _ _ (proj1 E)). Qed.
Lemma seq_exit p q:exits q->exits (Seq p q).
Proof.
 intros M s t C E. destruct (Unpack.separate _ _ _ _ _ E) as [[W _]|(u&G&J)];
 [contradiction|exact (M _ _ (outcome_ok _ _ _ _ C G) J)].
Qed.
Lemma scope_exit key sh f xs p:exits p->exits (DecCall key sh f xs p).
Proof.
 intros M s t C E. destruct (BorrowWrite.after _ _ _ _ _ _ _ C E) as (v&u&h&(vs&_&A)&_&H&->).
 exact (M (Meter.later s key v u) _ (from_end _ _ _ _ _ C A) H).
Qed.
Lemma either base key L e p q:exits p->safe base key L p->safe base key L q->
 safe base key L (Seq (If e p Skip) q).
Proof.
 intros B M A s v t Y C I N E. destruct (Unpack.separate _ _ _ _ _ E) as [[W H]|(u&G&J)].
 - destruct (FrameFields.fork _ _ _ _ _ _ H) as (w&_&X). destruct (negb _);
   [exact (M _ _ _ Y C I N X)|contradiction (W (proj1 (LoopCases.skip _ _ _ X)))].
 - destruct (FrameFields.fork _ _ _ _ _ _ G) as (w&_&X). destruct (negb _).
   + exfalso;exact (B _ _ C X).
   + destruct (LoopCases.skip _ _ _ X) as [_ ->];exact (A _ _ _ Y C I N J).
Qed.
Lemma ignore base key L other sh e p :key<>other->fresh L other=true->safe base key L p->
 safe base key L (Dec other sh e p).
Proof.
 intros X D M s v t Y C I N E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (z&u&_&_&R&->).
 exact (M (set_var other z s) _ _ Y C (DigitsArea.local _ _ _ _ _ D I) (update _ _ _ _ X N) R).
Qed.
Lemma carry base L s u:state_of base L s->patch base s u->state_of base L (set_locals (locals s) u).
Proof.
 intros [I J] [G _]. split;[unfold DigitMemory.anchor;cbn [set_locals globals];rewrite G;exact I|].
 intros y fact H. destruct fact;exact (J y _ H).
Qed.
Lemma bind base key L other sh f xs p :key<>other->fresh L other=true->HeapTest.marked included f=true->
 safe base key L p->safe base key L (DecCall other sh f xs p).
Proof.
 intros X D B M s v t Y C I N E.
 destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&z&u&h&_&F&_&J&->).
 assert (K:patch base s u).
 { destruct F as (q&l&ret0&A&T&_).
   pose proof (basic_ok _ B _ _ _ _ A (Meter.entry s l) _ _ C (proj1 T)) as Z.
   unfold image in Z;injection Z as G H. split;[congruence|rewrite H;apply Buffer.same]. }
 refine (DigitsArea.join _ s u h K (M (Meter.later s other z u) v h Y (from_end _ _ _ _ _ C F)
   (DigitsArea.local _ _ _ _ _ D (carry _ _ _ _ I K)) (update _ _ (set_locals (locals s) u) _ X N) J)).
Qed.
Lemma workspace base key L other k p :key<>other->fresh L other=true->
 safe base key ((other,literal (plus base k))::L) p->
 safe base key L (Dec other One (start_ptr k) p).
Proof.
 intros X D M s v t Y C I N E.
 pose proof (WordData.add s (Var Global DigitMemory.ws) (lit k) base (W k) (proj1 I) (lit_ok s k)) as A.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ A E) as (u&F&->).
 refine (M (set_var other (V (plus base k)) s) _ _ Y C _ (update _ _ _ _ X N) F).
 apply DigitsArea.add;[apply WordData.local|apply DigitsArea.local;assumption].
Qed.
