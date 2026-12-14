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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population CellVars FrameFields FrameCode FrameCall Scratch Trap PolyCode HeapExact Partition Fence Spine SpineAlloc Borrow BorrowWrite TrieCode WitnessBound PoolRule PoolFacts PoolFlow PoolCall PoolAtoms PoolCheck LowerWrite BorrowMark PoolStart PoolPrefix PoolGate PoolBlock PoolGrow PoolRelease PoolReach.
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

Ltac single_name name code fn key B D s p l ret0 :=
 unfold lookup_code,name in B;rewrite code in B;cbn [binding fn] in B;
 destruct (_ && _)%bool eqn:G in B;[|discriminate B];
 apply Bool.andb_true_iff in G as [_ H];apply bool_decide_spec in H;cbn [params] in H;
 injection B as R N V0;subst p l ret0;
 repeat match goal with Y:list.LIST_REL _ (_::_) _ |- _=> inversion Y;clear Y;subst end;
 match goal with Y:list.LIST_REL _ nil _ |- _=>inversion Y;clear Y;subst end;
 cbn [snd] in *;
 match goal with Y:One=shape_of ?v |- _=>destruct v as [[w]| | ];try discriminate Y;
 assert (A:has key w s) by (unfold has;rewrite D;reflexivity) end.
Theorem all wide : (fst wide=true->restored)->primitives wide.
Proof.
 intros M f vs p l ret0 s r t X U B D N0 J E.
 pose proof (Seen.ok _ _ U) as C.
 change (existsb (fun g=>bool_decide (g=f)) special=true) in X.
 apply existsb_exists in X as (g&K&Y);apply bool_decide_spec in Y;subst f.
 destruct K as [<-|[<-|[<-|[<-|[<-|[<-|[<-|K]]]]]]];try contradiction.
 - split;[|intros I;discriminate].
   single_name HeapExact.addr PolyCode.code_alloc guestFn_alloc size B D s p l ret0.
   exact (heap_grows _ _ _ _ _ C J A E).
 - split;[|intros I;discriminate].
   single_name SpineAlloc.alloc BlockCode.code_scratch_alloc guestFn_scratch_alloc size B D s p l ret0.
   split;[exact (still wide _ _ (for_scratch _ _ _ C E) (proj1 J))|intros W;exact (scratch_drops s _ _ w C (proj2 J W) A E)].
 - split;[|intros I;discriminate].
   single_name fnew PoolStart.code_frame_mem_alloc guestFn_frame_mem_alloc size B D s p l ret0.
   split;[exact (still wide _ _ (for_frame _ _ _ C E) (proj1 J))|intros W;exact (frame_grows s _ _ w C (proj2 J W) A E)].
 - unfold lookup_code,save in B;rewrite PolyCode.code_heap_mark in B;cbn [binding guestFn_heap_mark] in B.
   destruct (_ && _)%bool in B;[|discriminate B]. injection B as R N V0;subst p.
   exact (saved _ _ _ _ J E).
 - split;[|intros I;discriminate].
   destruct (N0 eq_refl) as (w&->&G).
   unfold lookup_code,free in B;rewrite PolyCode.code_heap_release in B;cbn [binding guestFn_heap_release] in B.
   destruct (_ && _)%bool in B;[|discriminate B]. injection B as R N V0;subst p l ret0.
   exact (release_heap _ _ _ _ w J G ltac:(unfold has;rewrite D;reflexivity) E).
 - split;[|intros I;discriminate].
   single_name fback PoolStart.code_frame_mem_release guestFn_frame_mem_release mark B D s p l ret0.
   exact (frame_ok wide _ _ _ w M U J A E).
 - split;[|intros I;discriminate].
   single_name sback BorrowMark.code_scratch_release guestFn_scratch_release mark B D s p l ret0.
   exact (scratch_ok wide _ _ _ w M U J A E).
Qed.
Theorem heap_integrity p s :PoolReach.ordinary p->live p s->heap_ok (false,Mapped.lo) s.
Proof. intros H U;exact (proj1 (PoolReach.every false p s (all (false,Mapped.lo) ltac:(discriminate)) H U)). Qed.
Theorem witness :restored->WitnessBound.initial.
Proof. intros H;exact (PoolReach.entry (all (true,Mapped.lo) (fun _=>H))). Qed.
