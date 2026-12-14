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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances DigitMemory HeapRoom .
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade GradeRules GradeInvoke GradeCheck GradeTable OpIndex ExpChecked BasicGas Epilogue FrameChain FrameRefund FrameVisits CoreWrites DispatchMap JumpSlot JumpCheck PushWorld PushChecked SwapRule SwapLimit SwapNext SwapChecked StackMap LongMod Buffer NoEvmErr PushCode DigitsArea LongGrade GradeTrap FrameStore FrameCongruence Trap AccessNote BorrowTemp MarkBack HeapExact LoadTemp PushData OpcodeRange OpcodeTree LoadMap MemoryRule MemoryWrite IssueCharge StoreOpcode EndFrame EndOpcode CopyOpcode MemoryMap Store256 StoreBytes SafeCall PaintEffect PaintCode PaintLoop PaintWord LowerWrite KeySpace .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
Import FrameCode FrameFields FrameCall FrameContract.
Implicit Types (b k n:N).
Import Grade.
Implicit Types (l:Level).
Import GradeRules GradeInvoke.
From Candidate Require Import FeeTable.
Import GradeTable.
Implicit Types (D:grades).
Import GradeTable DispatchMap.
From Candidate Require Import RollOption.
From Candidate.Round Require Import LayerBound.
Implicit Types (Q:World->list Pair->Prop).
Import FrameChain Grade GradeTable.
Import LongGrade.
Import FrameStore FrameFields WordData.
Implicit Types (a:word 64) (i j:N) (fs:list Pair).
Import BorrowTemp MarkBack.
Implicit Types (e expr arg:exp 64).
Import LoadTemp.
Import PushData GradeTable Grade.
Implicit Types (lo hi:N).
Import OpcodeRange.
Import OpcodeTree.
Import Grade GradeTable DispatchMap FrameContract.
Import FrameFields WordData.
Implicit Types (base:word 64) (width len:N).
Import KeySpace.

Lemma make s v vs t a :proper s->ptr (image s) buf a->Buffer.area a 56->
 from s mk vs (Some (panSem.Return v)) t->PaintCode.delta a 56 s t.
Proof.
 intros C X Y (p&l&ret0&A&F&_). unfold lookup_code,mk in A;rewrite code_sk_make in A.
 cbn [Witness.binding guestFn_sk_make] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as V1 U Z;subst p l ret0.
 match type of F with run _ ?g _ _=>set (m0:=g) in * end.
 cbn [routine guestFn_sk_make panLang.body] in F.
 destruct (LowerWrite.after _ _ _ _ _ F eq_refl Logic.I) as (h1&G&J).
 destruct (LowerWrite.after _ _ _ _ _ J eq_refl Logic.I) as (h2&H&K).
 destruct (Unpack.leave _ _ _ _ K) as (_&_&_&->).
 assert (D:PaintCode.delta a 56 m0 h1).
 { eapply line_copy;[exact C|exact (X:gives m0 (Var Global buf) a)| |exact G].
   split;[split;[exact Y|lia]|lia]. }
 assert (X1:gives h1 (Var Global buf) a).
 { change (FLOOKUP (globals h1) buf=Some (V a)). rewrite (proj1 D). exact X. }
 refine (PaintCode.join _ _ m0 h1 h2 D _).
 eapply line_copy;[exact (outcome_ok _ m0 _ _ C G)|exact (WordData.add _ _ _ _ _ X1 (lit_ok h1 20))| |exact H].
 split;[split;[exact Y|]|lia]. change (w2n a<=w2n (plus a 20) /\ w2n (plus a 20)+32<=w2n a+56). destruct Y as [P _]. rewrite Cyclic.small_add by lia;lia.
Qed.
Lemma no_fault:NoEvmErr.safe mk.
Proof. apply NoEvmErr.pool. vm_cast_no_check (eq_refl true). Qed.
Lemma protect Q:lease Q buf 56->specification (with_guard Q) mk Open.
Proof.
 intros A vs s n r t P (f&fs&C&I&->) R F. pose proof F as (_&_&_&_&_&K).
 destruct r as [[| | | |v|id v|u]|];try contradiction;[|intros ->;exfalso;exact (no_fault _ _ _ _ P F)|exact Logic.I].
 destruct (A _ _ _ C I R) as (base&X&Y&D&U).
 destruct (make s _ _ t _ P X Y F) as [G [_ H]].
 assert (Z:FrameFields.reg (image t)=FrameFields.reg (image s)) by exact G.
 destruct (PushWorld.guarded (image s) (image t) _ _ C R
  ltac:(unfold PushWorld.same_key,ptr;rewrite Z;auto) (PushWorld.protect (image s) (image t) _ _ _ D H)) as (C1&R1&T).
 exists (total (image t) (f::fs)). split;[|split;[lia|assumption]].
 exists f,fs;split;[exact C1|split;[exact (U _ Z H)|reflexivity]].
Qed.
