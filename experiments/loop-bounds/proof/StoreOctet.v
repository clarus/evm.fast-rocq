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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple HeapRoom ScratchArena .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall CellVars CellCall StoreBytes .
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

Import asm panLang WordData FrameFields FrameCall PaintCode PaintLoop.
Implicit Types (base:word 64) (width len i j k n:N).
Import CopySlice.
Import CopySlice FrameFields WordData.
Implicit Types (f:funname) (key:varname) (e:exp 64).
Import SafeCall.
Import WordData PaintWord.
Implicit Types (expr:exp 64).
Import StoreBytes.

Definition stage key len p:=forall base width a s v t w,proper s->part base width a len->has key a s->
 has temp w s->run p s (Some (panSem.Return v)) t->delta base width s t.
Lemma word key len i e p:pointing key i e->i<len->stage key len p->
 stage key len (Seq (Store e (ref temp)) p).
Proof.
 intros A B M base width a s v t w C D H X E.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (u&G&J).
 destruct (PaintWord.store _ _ _ _ _ _ _ _ _ (subrange _ _ _ _ _ D B) (A _ _ H) (var _ _ _ X) G) as [_ [Y K]].
 exact (PaintCode.join _ _ _ _ _ Y (M _ _ _ _ _ _ _ (outcome_ok _ _ _ _ C G) D
  (CellVars.read_set _ _ _ _ H K) (CellVars.read_set _ _ _ _ X K) J)).
Qed.
Lemma finished key len e:stage key len (panLang.Return e).
Proof. intros base width a s v t w C D H X E;exact (commit _ _ _ _ _ _ _ _ _ C D H E). Qed.
Lemma pure s vs v u:proper s->from s swap vs (Some (panSem.Return v)) u->delta (W 0) 0 s u.
Proof.
 intros C F. pose proof (SafeCall.silent swap _ _ _ _ eq_refl C F) as A. unfold image in A;injection A as B D.
 split;[congruence|split;[exact (CellVars.endian _ _ _ _ _ F)|rewrite D;apply Buffer.same]].
Qed.
Lemma lift base width s u:delta (W 0) 0 s u->delta base width s u.
Proof.
 intros [G [B D]];split;[assumption|split;[assumption|]].
 intros w _;apply D;unfold Buffer.within;lia.
Qed.
Lemma declared:CellCall.declared swap One.
Proof.
 intros vs p l ret0 L. unfold lookup_code,swap in L;rewrite code_bswap64 in L.
 cbn [binding guestFn_bswap64] in L. destruct (_ && _)%bool;[injection L;auto|discriminate].
Qed.
Lemma next key len e p:key<>temp->stage key len p->
 stage key len (Seq (CellCall.assign temp swap [e]) p).
Proof.
 intros A M base width a s v t w C D H X E.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (h&G&J).
 destruct (CellCall.actual_result _ _ _ _ _ _ _ C declared G) as [(v1&u&_&(vs&_&F)&S&->)|(u&R&_)];[|contradiction].
 destruct v1 as [[z]| |];try discriminate S.
 exact (PaintCode.join _ _ s (Meter.later s temp (V z) u) t (lift _ _ _ _ (pure _ _ _ _ C F))
   (M _ _ _ _ _ _ _ (outcome_ok _ _ _ _ C G) D (CellVars.later _ _ _ _ _ _ A H) (WordData.local _ _ _) J)).
Qed.
Lemma start key len e p:key<>temp->stage key len p->clean key len (DecCall temp One swap [e] p).
Proof.
 intros A M base width a s v t C D H E.
 destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&v1&u&h&_&F&S&J&->).
 destruct v1 as [[z]| |];try discriminate S.
 exact (PaintCode.join _ _ s (Meter.later s temp (V z) u) h (lift _ _ _ _ (pure _ _ _ _ C F))
   (M _ _ _ (Meter.later s temp (V z) u) _ _ _ (from_end _ _ _ _ _ C F) D (CellVars.later _ _ _ _ _ _ A H) (WordData.local _ _ _) J)).
Qed.
Lemma either key len e p q:Terminal.exits p=true->clean key len p->clean key len q->
 clean key len (Seq (If e p Skip) q).
Proof.
 intros B M A base width a s v t C D H E. destruct (Terminal.either _ _ _ _ _ _ C B E) as [G|G];
 [exact (M _ _ _ _ _ _ C D H G)|exact (A _ _ _ _ _ _ C D H G)].
Qed.
Lemma writer:run_writer be64 8.
Proof.
 intros base width a s v val t C D (p&l&ret0&A&F&_). unfold lookup_code,be64 in A;rewrite code_st_be64 in A.
 cbn [binding guestFn_st_be64] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as V1 U Z;subst p l ret0.
 assert (M:clean addr 8 (routine guestFn_st_be64)).
 { cbn [routine guestFn_st_be64 panLang.body]. apply either;[reflexivity| |].
   - apply start;[discriminate|]. eapply word;[apply at0|lia|apply finished].
   - eapply call;[apply at0|exact short|lia|]. eapply call;[apply at_i|exact short|lia|apply commit]. }
 match type of F with run _ ?g _ _=>exact (M _ _ _ g _ _ C D eq_refl F) end.
Qed.
