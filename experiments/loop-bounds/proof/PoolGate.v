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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Syntax HeapFlow HeapTest Protected ScratchForty HeaderReturn HeapRoom HeapAddress BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
From InitE.InitE Require Import Parameters.
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (ks:list varname) (wide:bool*N) (e:exp 64) (i j k:N) (f:funname).
Import PoolRule.
Implicit Types (xs:list (exp 64)) (vs:list (v 64)) (kind:varkind).
Import PoolFacts.

Import PoolCheck.

Import PoolPrefix.

Definition trap :=strlit "trap_with".
Definition gate e (arg:exp 64) xs p :=Seq (If (Cmp Lower e arg) (FrameCode.issue trap xs) Skip) p.
Lemma apart p q : (forall s r t,run p s r t->globals t=globals s)->
 (forall s r t,run q s r t->globals t=globals s)->forall s r t,run (Seq p q) s r t->globals t=globals s.
Proof.
 intros P Q s r t E;destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&G&H)];
 [exact (P _ _ _ Y)|rewrite (Q _ _ _ H);exact (P _ _ _ G)].
Qed.
Lemma no_writes s r t :run (routine guestFn_trap_with) s r t->globals t=globals s.
Proof.
 revert s r t;cbn [routine guestFn_trap_with panLang.body].
 repeat apply apart.
 all:intros s r t [E H];rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
 try unfold sh_mem_store in E;
 repeat match type of E with context[match ?z with _=>_ end]=>destruct z end;
 injection E as R T;subst r t;reflexivity.
Qed.
Lemma trapped s xs r t : proper s->run (FrameCode.issue trap xs) s r t->globals t=globals s /\ r<>None.
Proof.
 intros C A. destruct (Unpack.direct (Some None) _ _ _ _ _ C A) as
 (h&z&(vs&F&(p&loc&ret0&L&G&_))&K). rewrite (InputGuard.trap_lookup _ _ _ _ L) in G.
 destruct K as [(v&->&_)|(Y&->&->)].
 - exfalso;exact (InputGuard.trap_no_value _ _ _ (proj1 G)).
 - split;[exact (no_writes _ _ _ G)|destruct z as [[]|];try contradiction;discriminate].
Qed.
Lemma opened s e (arg:exp 64) xs p a b r t : proper s->gives s e a->gives s arg b->
 run (gate e arg xs p) s r t->globals t=globals s \/ (w2n b<=w2n a /\ run p s r t).
Proof.
 intros C A B E. pose proof (WordData.compare s Lower _ _ _ _ A B) as K. cbn [word_cmp] in K;rewrite word_lo_w2n in K.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W H]|(u&H&G)];
 pose proof (Unpack.choice _ _ _ _ _ _ _ K H) as V0;destruct (w2n a<?w2n b) eqn:T.
 - left;exact (proj1 (trapped s _ _ _ C V0)).
 - contradiction (W (proj1 (LoopCases.skip _ _ _ V0))).
 - exfalso;exact (proj2 (trapped s _ _ _ C V0) eq_refl).
 - apply N.ltb_ge in T. destruct (LoopCases.skip _ _ _ V0) as [_ ->];right;auto.
Qed.
Lemma write s key e (arg:exp 64) w r t :gives s e w->
 run (Seq (Assign Global key e) (panLang.Return arg)) s r t->globals t=globals s |+ (key,V w).
Proof.
 intros X E. destruct (Unpack.separate _ _ _ _ _ E) as [[W H]|(u&H&G)].
 - contradiction (W (proj1 (Scratch.place _ _ _ _ _ _ X H))).
 - destruct (Scratch.place _ _ _ _ _ _ X H) as [_ ->].
   destruct (Unpack.leave _ _ _ _ G) as (v&_&_&->);reflexivity.
Qed.
Definition old := HeaderReturn.ptr.
Definition size := Body.lim.
Definition fresh := strlit "q".
Definition grow key e xs ys := Dec old One (Var Global key)
 (gate (Op Sub [e;ref old]) (ref size) xs (Dec fresh One HeapRoom.formula
 (gate e (ref fresh) ys (Seq (Assign Global key (ref fresh)) (panLang.Return (ref old)))))).
Lemma growing s key e xs ys a b w r t :proper s->ptr (image s) key a->has size w s->
 (forall u,globals u=globals s->gives u e b)->run (grow key e xs ys) s r t->
 globals t=globals s \/
 (w2n w<=w2n (word_sub b a) /\ w2n (HeapRoom.rounded a w)<=w2n b /\
 globals t=globals s |+ (key,V (HeapRoom.rounded a w))).
Proof.
 intros C A W B E. destruct (LoopCases.scope _ _ _ _ _ _ _ _ (A:gives s (Var Global key) a) E) as (u&G&->).
 set (g:=set_var old (V a) s) in *.
 assert (Y:has old a g) by apply WordData.local.
 assert (N:has size w g) by (apply FrameFields.other;[discriminate|assumption]).
 destruct (opened g _ (ref size) xs _ _ w _ _ C (WordData.sub _ _ _ _ _ (B g eq_refl) (var _ _ _ Y)) N G) as [Z|[I H]];[left;exact Z|].
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (HeapRoom.expression g a w Y N) H) as (h&J&->).
 set (j:=set_var fresh (V (HeapRoom.rounded a w)) g) in *.
 assert (X:has fresh (HeapRoom.rounded a w) j) by apply WordData.local.
 destruct (opened j _ (ref fresh) ys _ _ _ _ _ C (B j eq_refl) X J) as [Z|[O T]];[left;exact Z|].
 right;split;[exact I|split;[exact O|exact (write j key (ref fresh) _ _ _ _ X T)]].
Qed.
