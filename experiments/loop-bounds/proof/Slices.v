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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep BorrowLoop BorrowMark BorrowReturn HeapExact PaintCode PaintWord PaintLoop PaintEffect Partition Fence LowerWrite NewNode Terminal Parsing ResolveStep ArrayWalk.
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

Definition count := strlit "count".
Definition arr := strlit "arr".
Definition total := strlit "total".
Definition offkey := strlit "off".
Definition bytes := Op Add [ref pos;ref offkey].
Definition step := Panop Mul [ref index;lit 16].
Definition at0 := Op Add [ref arr;step].
Definition at8 := Op Add [ref arr;step;lit 8].
Definition rest := Seq (Assign Local offkey (Op Add [ref offkey;ref total]))
 (Assign Local index (Op Add [ref index;lit 1])).
Definition insert := Seq (Store at0 bytes) (Seq (Store at8 (ref total)) rest).
Definition turn := DecCall total One (strlit "rlp_item_total_unchecked") [bytes] insert.
Definition loop := While (cond count 1) turn.
Lemma fits_walk : follows count arr 1 turn.
Proof. repeat split;reflexivity. Qed.
Lemma store s t a e (f:exp 64) : pool s ->w2n a<line->gives s e a->
 (forall v,eval s f=Some v->shape_of v=One)->run (Store e f) s None t->
 stable s t /\ locals t=locals s.
Proof.
 intros P M G B E. assert (exists w,gives s f w) as (w&W).
 { destruct E as [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   unfold gives,V in G;rewrite G in E. destruct (eval s f) as [v|] eqn:Q;[|reject E].
   specialize (B _ eq_refl). destruct v as [[w]| | ];try discriminate B;exists w;exact Q. }
 destruct (PaintWord.store a 1 s a _ _ _ _ _ ltac:(unfold Buffer.within;lia) G W E) as [_ [T L]].
 exact (conj (LowerWrite.neutral s t a 1 P ltac:(unfold fits;lia) T) L).
Qed.
Lemma store_pair s t a i len w : proper s->i<=Mapped.hi->i+1<=len->w2n a<=line->
 (len<=ceiling->fits a (16*len))->has arr a s->has index (W i) s->has total w s->
 run insert s None t->i+1<=Mapped.hi /\ (pool s->len<=ceiling->stable s t).
Proof.
 intros C I D A M H X U E.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (u&F&J).
 destruct (LowerWrite.after _ _ _ _ _ J eq_refl Logic.I) as (h&B&K).
 assert (Y:gives s at0 (W (w2n a+i*16))) by (apply add_n;[exact (as_n _ _ _ (var _ _ _ H))|apply LastDigit.mul;exact X]).
 assert (R:Access.scalar bytes) by (intros g v V0;exact (Iteration.operator _ _ _ _ V0)).
 destruct (Access.word_write _ _ R _ C _ _ (proj1 F) Logic.I) as (b&Z&L).
 rewrite Y in Z;injection Z as <-. unfold mapped in L.
 assert (T:w2n a+i*16<2^64) by (unfold Mapped.hi in I;unfold line,HeapRoom.high in A;lia).
 rewrite natural in L by exact T. split;[lia|intros P N].
 specialize (M N);unfold fits in M.
 destruct (store s u (W (w2n a+i*16)) _ _ P ltac:(rewrite natural by exact T;lia) Y
  ltac:(intros v V0;destruct (R _ _ V0) as (?&->);reflexivity) F) as [G Q].
 assert (Y8:gives u at8 (W (w2n a+(i*16+8)))).
 { apply Triple.nested. apply add_n;[exact (as_n _ _ _ (var _ _ _ (CellVars.read_set s u _ _ H Q)))|].
   apply add_n;[apply LastDigit.mul;exact (CellVars.read_set s u _ _ X Q)|apply lit_ok]. }
 destruct (store u h (W (w2n a+(i*16+8))) _ (ref total) (proj1 G) ltac:(rewrite natural;pose proof Partition.bounded;lia) Y8
  ltac:(intros v V0;pose proof (var _ _ _ (CellVars.read_set s u _ _ U Q)) as D0;unfold gives in D0;rewrite D0 in V0;injection V0 as <-;reflexivity) B) as [W _].
 destruct (LowerWrite.after _ _ _ _ _ K eq_refl Logic.I) as (g&K1&K2).
 destruct (Unpack.setting _ _ _ _ _ K1) as (v1&_&_&->).
 destruct (Unpack.setting _ _ _ _ _ K2) as (v2&_&_&->).
 exact (Partition.chain _ _ _ G W).
Qed.


Lemma process a len : w2n a<=line->(len<=ceiling->fits a (16*len))->
 ArrayWalk.body count arr a 1 len turn.
Proof.
 intros A M s i t C I D [X [_ U]] E.
 destruct (BorrowWrite.after _ _ _ _ _ _ _ C E) as (v&u&h&(vs&_&B)&Y&H&->).
 destruct v as [[w]| | ];try discriminate Y.
 set (g:=Meter.later s total (ValWord w) u) in *.
 destruct (store_pair g h a i len w (from_end _ _ _ _ _ C B) I D A M
 (CellVars.later s u total arr _ _ ltac:(discriminate) U)
 (CellVars.later s u total index _ _ ltac:(discriminate) X) (WordData.local _ _ _) H) as [K R].
 split;[exact K|intros F P].
 pose proof (Partition.read (strlit "rlp_item_total_unchecked") vs s (ValWord w) u eq_refl C P B) as T.
 exact (Partition.chain s g h T (R (proj1 T) F)).
Qed.
Definition finish := panLang.Return (panLang.RStruct [ref arr;ref count]).
Definition start := Dec index One (lit 0) (Dec offkey One (lit 0) (Seq loop finish)).
Lemma prepared a len s v t : len<2^64->room a (w2n (W (len*16)))->proper s->pool s->
 has count (W len) s->has arr a s->run start s (Some (panSem.Return v)) t->stable s t.
Proof.
 intros B [A _] C P X Y E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) E) as (u&F&->).
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok _ 0) F) as (h&G&->).
 destruct (LowerWrite.after _ _ _ _ _ G eq_refl Logic.I) as (d&H&J).
 set (g:=set_var offkey (V (W 0)) (set_var index (V (W 0)) s)) in *.
 assert (U:data count arr a 0 len g).
 { split;[apply FrameFields.other;[discriminate|apply WordData.local]|].
   split;repeat (apply FrameFields.other;[discriminate|]);assumption. }
 assert (M:len<=ceiling->fits a (16*len)).
 { unfold ceiling,Mapped.hi,fits;intro K;rewrite natural in A by lia;lia. }
 destruct (many _ _ a len 1 turn g 0 d ltac:(lia) B fits_walk (process a len ltac:(lia) M) C ltac:(unfold Mapped.hi;lia) U H) as [_ [T _]].
 destruct (Unpack.leave _ _ _ _ J) as (z&_&_&->). exact (T P).
Qed.
Definition setup := DecCall arr One HeapExact.addr [Panop Mul [ref count;lit 16]] start.
Lemma build s v t len : proper s->pool s->len<2^64->has count (W len) s->
 run setup s (Some (panSem.Return v)) t->stable s t.
Proof.
 intros C P B H E. destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&y&u&h&F&G&Y&J&->).
 pose proof (LastDigit.mul _ _ _ 16 (var _ _ _ H)) as D. cbn [OPT_MMAP] in F. unfold gives in D;rewrite D in F.
 injection F as <-. destruct (Partition.alloc _ _ _ _ C P G) as (a&->&R&K).
 set (g:=Meter.later s arr (V a) u) in *.
 exact (Partition.chain s g h K (prepared a len g _ _ B R (from_end _ _ _ _ _ C G) (proj1 K)
 (CellVars.later s u arr count _ _ ltac:(discriminate) H) (WordData.local _ _ _) J)).
Qed.
Theorem slices s vs v t : proper s->pool s->
 from s (strlit "rlp_list_to_slices") vs (Some (panSem.Return v)) t ->stable s t.
Proof.
 intros C P (p&l&ret0&L&E&_).
 unfold lookup_code in L;rewrite code_rlp_list_to_slices in L. cbn [binding guestFn_rlp_list_to_slices] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J K Z;subst p.
 change (run (DecCall count One (strlit "rlp_list_count") [ref pos;ref (strlit "len")] setup)
 (Meter.entry s l) (Some (panSem.Return v)) t) in E.
 destruct (Terminal.returned _ _ _ _ _ _ _ _ (C:proper (Meter.entry s l)) E)
 as (args&y&u&h&_&B&Y&H&->). destruct y as [[w]| | ];try discriminate Y.
 pose proof (Partition.read (strlit "rlp_list_count") args (Meter.entry s l) _ _ eq_refl C P B) as T.
 set (g:=Meter.later (Meter.entry s l) count (ValWord w) u) in *.
 refine (Partition.chain s g h T (build g _ _ (w2n w) (from_end (Meter.entry s l) _ _ _ _ C B) (proj1 T) (word_span _) _ H)).
 rewrite id_n;apply WordData.local.
Qed.
