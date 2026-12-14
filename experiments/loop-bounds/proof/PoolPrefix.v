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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart.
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


Definition checked wide p s :=quiet p=true \/ exists ks,guard ks p=true /\ env wide ks s.
Lemma skip p s q t :live p s ->quiet p=true->edge p s q t->quiet q=true.
Proof.
 intros U M E. pose proof (Seen.ok _ _ U) as C.
 destruct E as [p q s|p q s t J|e p q s w W|x sh e p s v W J|e p s G|e p s z t G J L|
   k0 f xs s args p loc ret V0 D Z|x sh f xs q s args p loc ret V0 D Z|
   k0 id x q f xs s args p loc ret eid v sh u V0 D Z J F L I|x sh f xs q s args p loc ret v u V0 D Z J F];
 cbn [quiet] in M;try discriminate M;try exact M.
 - apply Bool.andb_true_iff in M;tauto.
 - apply Bool.andb_true_iff in M;tauto.
 - apply Bool.andb_true_iff in M;destruct (negb _);tauto.
 - destruct k0 as [[[|] [h|]]|];try discriminate M. apply bool_decide_spec in M;subst f.
   rewrite (proj1 C) in D. rewrite (InputGuard.trap_lookup _ _ _ _ D);reflexivity.
 - destruct k0;discriminate M.
Qed.
Lemma invoke wide ks s p f xs vs loc ret :
 inv wide s->proper s->allowed ks f xs=true ->
 lookup_code (code s) f vs=Some (p,(loc,ret))->checked wide p (Meter.entry s loc).
Proof.
 intros J C H D. rewrite (proj1 C) in D. pose proof (PoolFacts.entry _ _ _ _ _ D) as B.
 destruct (permitted wide _ _ _ H) as [N _]. unfold allowed_body in B.
 destruct (bool_decide (f=entryName)) eqn:Y;[apply bool_decide_spec in Y;contradiction|].
 destruct (HeapTest.marked _ _) eqn:T;[left;assumption|right;exists [];split;[exact B|]].
 split;[exact J|intros key H0;contradiction].
Qed.
Theorem step wide p s q t :primitives wide->live p s->checked wide p s->edge p s q t->checked wide q t.
Proof.
 intros A U [Y|(ks&H&J)] E;[left;exact (skip _ _ _ _ U Y E)|].
 pose proof (Seen.ok _ _ U) as C. pose proof (closed wide A (clock s)) as M.
 destruct E as [p q s|p q s t K|e p q s w W|x sh e p s v W K|e p s G|e p s z t G K L|
   k0 f xs s args p loc ret V0 D Z|x sh f xs q s args p loc ret V0 D Z|
   k0 id x q f xs s args p loc ret eid v sh u V0 D Z K F L I|x sh f xs q s args p loc ret v u V0 D Z K F];
 cbn [guard] in H;repeat rewrite Bool.andb_true_iff in H.
 - right;exists ks;tauto.
 - destruct H as [X Y]. right;exists ks;split;[exact Y|].
   exact (PoolFacts.normal _ _ _ (sound wide _ M p ks X _ _ _ (N.le_refl _) (Successor.next _ _ _ _ U (Seen.lhs _ _ _)) J
    (conj K Completion.normal))).
 - right;exists ks;destruct (negb _);tauto.
 - destruct H as [X Y];right;exists ks;split;[exact Y|split;[exact (proj1 J)|apply local;[exact X|exact (proj2 J)]]].
 - right;exists ks;split;[exact H|exact J].
 - right;exists ks;split;[exact H|].
   pose proof (Successor.next _ _ _ _ U (Seen.body _ _ _ G)) as P.
   destruct (sound wide _ M p ks H (dec_clock s) z t ltac:(cbn [dec_clock set_clock clock];lia)
     P J (ends _ _ _ _ P K)) as [B Y]. split;[exact B|apply Y;destruct z as [[]|];try discriminate L;exact Logic.I].
 - refine (invoke wide ks s p f xs args loc ret (proj1 J) C _ D).
   destruct k0 as [[vk [[id [x q]]|]]|];cbn [guard] in H;repeat rewrite Bool.andb_true_iff in H;tauto.
 - exact (invoke wide ks s p f xs args loc ret (proj1 J) C (proj1 (proj1 H)) D).
 - destruct H as [[[B R] X] Y]. right;exists ks;split;[exact Y|].
   pose proof (Successor.next _ _ _ _ U (Seen.invoke _ _ _ _ _ _ _ _ V0 D Z)) as T.
   exact (PoolFacts.after _ _ _ _ _ _ J X (proj1 (pay _ _ _ _ _ _ _ _ _ _ _ _ M (N.le_refl _) C J B V0 D Z T K))).
 - destruct H as [[B X] Y]. right;exists (adds ks x f);split;[exact Y|].
   pose proof (Successor.next _ _ _ _ U (Seen.invokeLet _ _ _ _ _ _ _ _ _ _ V0 D Z)) as T.
   exact (PoolFacts.later _ _ _ _ _ _ _ J X (pay _ _ _ _ _ _ _ _ _ _ _ _ M (N.le_refl _) C J B V0 D Z T K)).
Qed.
