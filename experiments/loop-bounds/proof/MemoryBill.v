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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple HeapRoom ScratchArena HeaderReturn LastDigit NormalBits ShiftMask DivideCode .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall PoolRule PoolGate PoolStart PoolGrow FrameStore MemorySpan FrameChain CoreWrites FrameCongruence PushCode PushWorld FrameSpace MemoryLayout ExpandResult Saturating Reservoir BitCount CellVars SatWord RoundBytes Quote QuoteTail QuoteEnd QuoteRead ChargeGas GradeTable CapacityRaise GradeRules GradeInvoke Expansion MemoryRule MemoryDebit .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:words.word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:words.word 64).

Import asm panLang WordData FrameFields FrameCall PaintCode PaintLoop.
Implicit Types (base:words.word 64) (width len i j k n:N).
Import CopySlice.
Import CopySlice FrameFields WordData.
Implicit Types (fn:funname) (key:varname) (e:exp 64).
Import SafeCall.
Import FrameCode FrameStore FrameFields FrameChain FrameCall WordData.
Implicit Types (m:World) (f:Pair) (fs:list Pair) (roof:words.word 64).
Import FrameSpace FrameChain FrameFields FrameStore.
Implicit Types (Q:World->list Pair->Prop).
Import MemoryLayout.
Implicit Types (amount expr arg:exp 64).
Import FrameStore FrameFields WordData.
Implicit Types (val resultv:panSem.v 64).
Import SatWord.
Import RoundBytes SatWord WordData.
Implicit Types (off lenval:panSem.v 64).
Import Quote.
Import QuoteTail.
Import QuoteEnd.
Import Grade GradeTable FrameFields FrameStore.
Implicit Types (l:Level).
Import MemoryRule.
Import MemoryDebit.
Implicit Types (budget:N).

Definition stopped Q budget r m:=r<>None /\ forall tgt final,post (with_guard Q) tgt final budget r m.
Definition paid Q l budget off lenval m:=has_level (with_guard Q) l budget m /\ held m off lenval.
Definition billed Q l budget off lenval s r t p :=stopped Q budget r (image t) \/
 exists u,proper u /\ locals u=locals s /\ paid Q l budget off lenval (image u) /\ run p u r t.
Definition bill e amount p:= Seq (issue GradeTable.charge [e]) (Seq (issue ExpandCode.expand [amount]) p).
Lemma charge Q s budget r t l e amount p off lenval x fee i k:safe Q->proper s->Trap.relevant r->
 has_level (with_guard Q) Open budget (image s)->sized (image s) i->
 (l=Open \/ l=Charged)->can_weaken (cost x) l=true->w2n fee<=w2n x->
 round_ok i k->k<2^64->(fee<>W ReachGuard.last->cover (i+k) off lenval)->
 gives s e x->gives s amount (W k)->
 (forall u,locals u=locals s->gives u amount (W k))->
 run (bill e amount p) s r t->billed Q l budget off lenval s r t p.
Proof.
 intros M P T I D K X H B U L Y _ V0 E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W0 F]|(u&F&J)];
 destruct (debit _ _ _ _ _ _ _ _ _ _ M P I D H X Y F) as [(Z&A&C&G&R)|N0];
 [contradiction|left;exact N0| |contradiction (proj1 N0 eq_refl)].
 pose proof (outcome_ok _ _ _ _ P F) as P1.
 destruct (SafeCall.prefix _ _ _ _ _ _ quiet P1 T J) as (h&O&N1).
 destruct (expanded _ _ _ _ _ _ _ _ _ _ (proj1 M) P1 K A C B U (L G) (V0 _ R) O) as [A1 [B1 R1]].
 right;exists h;split;[exact (outcome_ok _ _ _ _ P1 O)|split;[congruence|split;[split;assumption|assumption]]].
Qed.
Definition keyx:=strlit "x".
Definition grow:=RField 1 (ref keyx).
Definition price:=RField 0 (ref keyx).
Lemma fields s x k:CellVars.data s keyx (pair x (W k))->
 gives s price x /\ gives s grow (W k).
Proof.
 intros A. unfold CellVars.data in A;unfold gives,price,grow;cbn [eval ref];rewrite A;split;reflexivity.
Qed.
Lemma raised s x k u:CellVars.data s keyx (pair x (W k))->locals u=locals s->gives u grow (W k).
Proof. intros A B. apply (proj2 (fields u x k ltac:(unfold CellVars.data;rewrite B;exact A))). Qed.
Lemma has_pair s e expr Q off lenval p budget r t:safe Q->proper s->Trap.relevant r->
 has_level (with_guard Q) Open budget (image s)->eval s e=Some off->eval s expr=Some lenval->
 run (DecCall keyx (Comb [One;One]) Quote.total [e;expr] p) s r t->
 exists u h x k i,proper u /\ image u=image s /\ CellVars.data u keyx (pair x (W k)) /\
 (forall key val,key<>keyx->CellVars.data s key val->CellVars.data u key val) /\
 sized (image u) i /\ round_ok i k /\ k<2^64 /\ (x<>W ReachGuard.last->cover (i+k) off lenval) /\
 run p u r h /\ image t=image h.
Proof.
 intros [M _] P T (n&(f&fs&C&J&->)&_&R) A B E.
 destruct (exposed _ _ Quote.total _ _ _ _ _ (SafeCall.known Quote.total eq_refl) P T E) as (vs&v&u&h&F&G&_&Y&->).
 cbn [OPT_MMAP] in F;rewrite A,B in F;injection F as <-.
 destruct (MemoryRule.priced _ _ _ _ _ _ _ _ M P C J R G) as (i&D&x&k&->&K&X&L).
 pose proof (SafeCall.silent Quote.total _ _ _ _ eq_refl P G) as V0.
 exists (Meter.later s keyx (pair x (W k)) u),h,x,k,i.
 split;[exact (from_end _ _ _ _ _ P G)|split;[exact (eq_sym V0)|split;[apply CellVars.put|]]].
 split;[intros key val U H;unfold Meter.later;apply CellVars.other;[exact U|exact H]|].
 split;[change (sized (image u) i);rewrite <-V0;exact D|].
 split;[exact X|split;[exact K|split;[exact L|split;[exact Y|reflexivity]]]].
Qed.
