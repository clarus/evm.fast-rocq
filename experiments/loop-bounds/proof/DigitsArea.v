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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr LocalKind .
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

Inductive Fact := literal (w:word 64) | typed (sh:shape).
Definition Context :=list (varname*Fact).
Implicit Types (L:Context).
Definition holds s key (d0:Fact) :=
 match d0 with literal w=>has key w s|typed sh=>LocalKind.held key sh s end.
Definition state_of base L s :=DigitMemory.anchor base s /\
 forall key fact,In (key,fact) L -> holds s key fact.
Definition fresh L key:=forallb (fun pair=>LocalKind.fresh (fst pair) key) L.
Definition stable L p:=forallb (fun item=>match snd item with
 | literal _=>match motion unitUp (fst item) p with Some false=>true|_=>false end
 | typed _=>LocalKind.checked (fst item) p end) L.
Definition patch base s t:=globals t=globals s /\ Buffer.limited base 640 (memory s) (memory t).
Lemma same base s:patch base s s.
Proof. split;[reflexivity|apply Buffer.same]. Qed.
Lemma join base s t u:patch base s t->patch base t u->patch base s u.
Proof. intros [A B] [C D];split;[congruence|eapply Buffer.join;eassumption]. Qed.
Lemma move base L s p r t:stable L p=true->proper s->state_of base L s->run p s r t->
 Motion.returns r->patch base s t->state_of base L t.
Proof.
 intros M C [A X] E R [G _]. split;[unfold DigitMemory.anchor;rewrite G;exact A|].
 intros key fact H. specialize (X _ _ H). apply forallb_forall with (x:=(key,fact)) in M;[|assumption].
 destruct fact;cbn [fst snd] in M.
 - destruct (motion _ _ _) as [[|]|] eqn:K;try discriminate M.
   exact (proj2 (MotionProof.sound _ _ _ _ K _ _ _ _ X (proj1 E) R)).
 - exact (LocalKind.verified _ _ _ M _ _ _ C X E R).
Qed.
Lemma local base L s key v: fresh L key=true->state_of base L s->
 state_of base L (set_var key v s).
Proof.
 intros M [A X]. split;[exact A|]. intros y fact H. specialize (X _ _ H).
 apply forallb_forall with (x:=(y,fact)) in M;[|assumption]. cbn [fst] in M.
 destruct fact;[apply FrameFields.other;[|exact X]|exact (LocalKind.new _ _ _ s s v M X)].
 unfold LocalKind.fresh in M. destruct (decide _);[discriminate|assumption].
Qed.
Lemma add base L s key fact:holds s key fact->state_of base L s->state_of base ((key,fact)::L) s.
Proof. intros M [A X];split;[exact A|]. intros y d0 [E|H];[injection E as <- <-;exact M|apply X,H]. Qed.
Definition clean base L p:=forall s r t,Buffer.area base 640->proper s->state_of base L s->
 run p s r t->viable r->patch base s t.
Lemma seq base L p q:stable L p=true->clean base L p->clean base L q->clean base L (Seq p q).
Proof.
 intros S A B s r t Y C I E R. destruct (Unpack.separate _ _ _ _ _ E) as [[W H]|(u&G&J)].
 - exact (A _ _ _ Y C I H R).
 - pose proof (A _ _ _ Y C I G Logic.I) as K. refine (join _ _ _ _ K (B u r t Y (outcome_ok _ _ _ _ C G) _ J R)).
   exact (move _ _ _ _ _ _ S C I G Logic.I K).
Qed.
