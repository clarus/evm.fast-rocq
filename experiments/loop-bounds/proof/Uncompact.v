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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice HeaderReturn HeapRoom HeapAddress LastDigit Triple.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk Slices NibbleStores KeyBytes OddByte.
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
Import FrameFields WordData.
Implicit Types (e:exp 64) (i j k:N).
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (stk l:list (word 64)) (fuel:nat).
Import Spine.
Import SpineAlloc.
Import SpineWrite.
Implicit Types (ks:list varname) (strict:bool).
Import SpineStep.
Import SpineFlow.
Import SpinePush.
Import SpineLoop.
Import SpineBound.
Import TrieSilence.
Import FrameFields Completion Unpack WordData Spine.
Implicit Types (g worldB:World) (f:funname) (R:WorldFlow.relation).
Import Borrow Spine SpineWrite.
Import Borrow Spine SpineWrite WordData.
Import BorrowWrite Borrow.
Import BorrowPush.
Import BorrowStep.
Import BorrowLoop.
Import BorrowMark.
Import Borrow FrameFields Completion Unpack WordData Spine SpineWrite.
Implicit Types (len low off:N).
Import Partition.
Import Partition.
Implicit Types (keys:list varname).
Import Partition LowerWrite.
Import Partition.
Import Terminal.
Import Parsing.
Import ArrayWalk.
Import NibbleStores.

Import OddByte.
Definition code e (f g:exp 64) :=
 DecCall dest One HeapExact.addr [double (ref lenkey)]
 (Dec start One (lit 0) (Seq (initial e f) (Seq call (panLang.Return g)))).
Definition ok p := forall s len v t,proper s->pool s->1<=len<2^64->has lenkey (W len) s->
 run p s (Some (panSem.Return v)) t ->stable s t.
Lemma setup e (f g:exp 64) : ok (code e f g).
Proof.
 intros s len v t C P D H E. destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&y&u&h&F&G&Y&J&->).
 pose proof (twice _ _ _ (var _ _ _ H)) as Q. cbn [OPT_MMAP] in F;unfold gives in Q;rewrite Q in F.
 injection F as <-. destruct (Partition.alloc _ _ _ _ C P G) as (a&->&R&K).
 set (b0:=Meter.later s dest (V a) u) in *.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok b0 0) J) as (j&L&->).
 destruct (LowerWrite.after _ _ _ _ _ L eq_refl Logic.I) as (d&X&Z).
 destruct (LowerWrite.after _ _ _ _ _ Z eq_refl Logic.I) as (m0&B&T).
 set (b1:=set_var start (V (W 0)) b0) in *.
 destruct (prefix b1 d a len e f (proj1 K)
 (FrameFields.other b0 start dest _ _ ltac:(discriminate) (WordData.local _ _ _))
 (FrameFields.other b0 start lenkey _ _ ltac:(discriminate)
  (CellVars.later s u dest lenkey _ _ ltac:(discriminate) H)) (WordData.local _ _ _) X)
 as (P0&M&A&N&i&I&O).
 destruct (main d _ _ _ _ D I R (outcome_ok _ b1 _ _ (from_end s _ _ _ _ C G) X) P0 A N O B) as [W U].
 destruct (Unpack.leave _ _ _ _ T) as (v0&_&_&->). exact (Partition.chain s b1 m0 K (Partition.chain b1 d m0 (M W) U)).
Qed.
Lemma skip key e p :key<>lenkey->ok p->ok (Dec key One e p).
Proof.
 intros A B s len v t C P D H E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (y&u&_&_&J&->).
 exact (B (set_var key y s) len _ _ C P D (FrameFields.other _ _ _ _ _ (not_eq_sym A) H) J).
Qed.
Definition owner := routine guestFn_compact_to_nibbles.
Definition path := match owner with Seq _ p=>p|_=>Skip end.
Lemma sound : ok path.
Proof. cbn [path owner routine guestFn_compact_to_nibbles panLang.body].
 repeat (apply skip;[discriminate|]). apply setup. Qed.
Lemma body_ok s v t : proper s->pool s->run owner s (Some (panSem.Return v)) t->stable s t.
Proof.
 intros C P E. change (run (Seq (If (FrameCode.eq0 (ref lenkey)) (fault [lit 5]) Skip) path) s (Some (panSem.Return v)) t) in E.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&G)];
 destruct (FrameFields.equal_case _ _ _ _ _ _ Y) as [[_ B]|(w&X&M&B)].
 - contradiction (failed _ _ _ _ C B Logic.I).
 - contradiction (W (proj1 (LoopCases.skip _ _ _ B))).
 - contradiction (failed _ _ _ _ C B Logic.I).
 - destruct (LoopCases.skip _ _ _ B) as [_ ->].
   assert (R:1<=w2n w) by (destruct (N.eq_dec (w2n w) 0) as [Z|];[pose proof (id_n w) as N;rewrite Z in N;congruence|lia]).
   refine (sound s (w2n w) v t C P (conj R (word_span _)) _ G). rewrite id_n;exact X.
Qed.
Theorem compact s vs v t : proper s->pool s->
 from s (strlit "compact_to_nibbles") vs (Some (panSem.Return v)) t ->stable s t.
Proof.
 intros C P (p&l&ret0&L&E&_).
 unfold lookup_code in L;rewrite code_compact_to_nibbles in L. cbn [binding guestFn_compact_to_nibbles] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p.
 exact (body_ok (Meter.entry s l) _ _ C P E).
Qed.
