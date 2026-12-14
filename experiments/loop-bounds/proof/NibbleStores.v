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

Definition dest := strlit "out".
Definition double e := Panop Mul [lit 2;e].
Lemma twice s e i : gives s e (W i)->gives s (double e) (W (2*i)).
Proof.
 unfold gives,V,double,lit,W. intros A. cbn [eval OPT_MMAP]. rewrite A.
 change (Some (ValWord (word_mul (n2w 2:word 64) (n2w i)))=Some (ValWord (n2w (2*i)))).
 rewrite word_mul_n2w;reflexivity.
Qed.
Definition slot j := if j=?0 then Op Add [ref dest;double (ref index)]
 else Op Add [ref dest;double (ref index);lit j].
Lemma slot_ok s a i j : has dest a s->has index (W i) s->
 gives s (slot j) (W (w2n a+(2*i+j))).
Proof.
 intros A X. unfold slot. destruct (j=?0) eqn:B.
 - apply N.eqb_eq in B;subst j;rewrite N.add_0_r.
   apply add_n;[exact (as_n _ _ _ (var _ _ _ A))|apply twice;exact X].
 - apply Triple.nested. apply add_n;[exact (as_n _ _ _ (var _ _ _ A))|].
   apply add_n;[apply twice;exact X|apply lit_ok].
Qed.
Lemma store s t a e (f:exp 64) : pool s ->w2n a<line->gives s e a->
 run (StoreByte e f) s None t->stable s t /\ locals t=locals s.
Proof.
 intros P M G E. assert (R:Buffer.area (W 0) line).
 { unfold Buffer.area;rewrite natural by lia;pose proof Partition.bounded;lia. }
 assert (X:Buffer.within (W 0) line a) by (unfold Buffer.within;rewrite natural by lia;lia).
 destruct (PaintWord.byte _ _ _ _ _ _ _ _ R X G E) as [_ [T L]].
 exact (conj (LowerWrite.neutral s t (W 0) line P ltac:(unfold fits;rewrite natural by lia;lia) T) L).
Qed.
Definition safe k p := forall s a i t,pool s->w2n a+2*(i+k)<=line->
 has dest a s->has index (W i) s->run p s None t->stable s t.
Lemma dec k key e p : key<>dest->key<>index->safe k p->safe k (Dec key One e p).
Proof.
 intros K N H s a i t P R A X E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&J&->).
 exact (H (set_var key v s) _ _ _ P R (FrameFields.other _ _ _ _ _ (not_eq_sym K) A)
   (FrameFields.other _ _ _ _ _ (not_eq_sym N) X) J).
Qed.
Lemma write k j e p : j<2*k->safe k p->safe k (Seq (StoreByte (slot j) e) p).
Proof.
 intros K H s a i t P R A X E. destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (u&F&J).
 destruct (store s u (W (w2n a+(2*i+j))) _ _ P ltac:(rewrite natural;pose proof Partition.bounded;lia)
   (slot_ok s a i j A X) F) as [T L].
 exact (Partition.chain _ _ _ T (H u a i t (proj1 T) R (CellVars.read_set s u _ _ A L) (CellVars.read_set s u _ _ X L) J)).
Qed.
Lemma stop k key e :safe k (Assign Local key e).
Proof. intros s a i t P R A X E. destruct (Unpack.setting _ _ _ _ _ E) as (w&_&_&->). exact (Partition.id s P). Qed.
Definition band k p := forall s a i t,proper s->w2n a<=line+1->i<=Mapped.hi->has dest a s->
 has index (W i) s->run p s None t->i+k<=Mapped.hi.
Lemma first k key e (f:exp 64) p : k<=4->key<>dest->key<>index->
 band k (Dec key One e (Seq (StoreByte (slot 0) f) p)).
Proof.
 intros K L M s a i t C R I A X E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&J&->).
 destruct (LowerWrite.after _ _ _ _ _ J eq_refl Logic.I) as (h&B&_).
 destruct (Access.byte_write _ _ (set_var key v s) C _ _ (proj1 B) Logic.I) as (w&G&H).
 pose proof (slot_ok (set_var key v s) a i 0 (FrameFields.other _ _ _ _ _ (not_eq_sym L) A)
   (FrameFields.other _ _ _ _ _ (not_eq_sym M) X)) as T.
 unfold gives in T;rewrite T in G;injection G as <-.
 change (mapped (W (w2n a+(2*i+0)))) in H;unfold mapped,Mapped.hi in H;unfold Mapped.hi in *;unfold line,HeapRoom.high in R. rewrite natural in H by lia. lia.
Qed.
