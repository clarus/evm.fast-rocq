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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Syntax HeapFlow HeapTest Protected ScratchForty HeaderReturn HeapRoom HeapAddress BlockCode Under ScratchArena HeapCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix PoolGate PoolBlock PoolGrow PoolRelease PoolReach PoolAll TableCode Terminal DispatchCount HeapFloor .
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
Import PoolGate.
Import PoolBlock.
Import PoolGrow.
Import PoolRelease.
Import PoolAll.
Implicit Types (n m d:N).
Import HeapFloor.
From Candidate Require Import InputGuard.
Import WordData Contract Invoke Iteration Guards HeaderReturn ScratchArena HeapCode HeapRoom.
Lemma alloc s w (z:word 64) n : proper s -> here s hp w -> has lim z s ->good_ptr (false,n) w->
 cert s (routine guestFn_alloc) 2 never (fun _ t=>above (n+w2n z) t).
Proof.
 intros C P N [[L U] I]. cbn [snd] in L. cbn [routine guestFn_alloc body].
 eapply let_in;[exact P|].
 set (m:=set_var ptr (V w) s).
 assert (A:has ptr w m) by apply WordData.local.
 assert (B:has lim z m) by (apply fresh_scope;[discriminate|assumption]).
 pose proof (WordData.compare m Lower _ _ _ _ (WordData.sub _ _ _ _ _ (lit_ok m high) (WordData.var _ _ _ A)) (WordData.var _ _ _ B)) as D.
 cbn [word_cmp] in D;rewrite word_lo_w2n in D.
 eapply Guards.guard;[exact D|intros;apply ScratchArena.trapped;[exact C|lia]|].
 intros J;apply N.ltb_ge in J.
 eapply let_in;[exact (expression _ _ _ A B)|].
 set (k:=set_var valueName (V (rounded w z)) m).
 assert (Y:has valueName (rounded w z) k) by apply WordData.local.
 pose proof (WordData.compare k Lower _ _ _ _ (lit_ok k high) (WordData.var _ _ _ Y)) as G.
 cbn [word_cmp] in G;rewrite word_lo_w2n,natural in G by (unfold high;lia).
 eapply Guards.guard;[exact G|intros;apply ScratchArena.trapped;[exact C|lia]|].
 intros T;apply N.ltb_ge in T.
 eapply (write_global _ _ _ (V (rounded w z)));[exact Y|].
 eapply (Contract.done _ _ (V w)).
 - exact (fresh_scope ptr valueName w m (V (rounded w z)) ltac:(discriminate) A).

 - change (above (n+w2n z) (set_global hp (V (rounded w z)) k)).
   exists (rounded w z);split;[exact (here_set _ _ _)|].
   split;[cbn [snd];split;[pose proof (bounds _ _ U J);lia|exact T]|].
   unfold rounded;rewrite w2n_align;change (2^3) with 8;lia.
Qed.
Theorem priced n:n<2^64->HeapFloor.cost HeapExact.addr [V (W n)] n.
Proof.
 intros M s k v t C (w&A&B) (p&l&ret0&L&E&T). unfold lookup_code,HeapExact.addr in L;rewrite PolyCode.code_alloc in L.
 cbn [binding guestFn_alloc] in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as X I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 pose proof (proj2 (alloc u w (W n) k C A eq_refl B _ _ (proj1 E))) as H end.
 cbn [Contract.holds] in H. rewrite natural in H by exact M;exact H.
Qed.
