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

Definition key:=strlit "key".
Definition encode e:=FrameCode.issue StoreBytes.emit [e;ref key].
Lemma emit_key s t a e:proper s->has key a s->Buffer.area a 32->run (encode e) s None t->
 PaintCode.delta a 32 s t.
Proof.
 intros P X D E. destruct (FrameCall.regular _ _ _ _ P E) as (vs&u&R&(x0&F)&->).
 cbn [OPT_MMAP] in R;rewrite (WordData.var _ _ _ X) in R.
 destruct (eval s e) as [z|];[|discriminate R];injection R as <-.
 exact (Store256.effect _ _ a s _ _ u P ltac:(split;[exact D|lia]) F).
Qed.
Lemma store Q p e:lease Q work 32->ensures (with_guard Q) Charged p Charged Closed->
 ensures (with_guard Q) Charged (Dec key One (Var Global work) (Seq (encode e) p)) Charged Closed.
Proof.
 intros A B s k r t P I E. apply Trap.required. intros T.
 pose proof I as (n&(f&fs&C&J&L)&_&R).
 destruct (A _ _ _ C J R) as (a&X&Y&_).
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (X:gives s (Var Global work) a) E) as (h1&F&->).
 set (m0:=set_var key (V a) s) in *.
 destruct (SafeCall.prefix _ _ _ m0 _ _ (SafeCall.known StoreBytes.emit eq_refl) P T F) as (u&G&H).
 refine (B u _ _ h1 (outcome_ok _ m0 _ _ P G) _ H).
 refine (use_lease Q _ _ m0 k u A _ I). intros b X1 D.
 assert (Z:b=a) by (change (ptr (image s) work b) in X1;unfold FrameFields.ptr in X,X1;rewrite X in X1;injection X1 as <-;reflexivity).
 subst b. exact (emit_key m0 u _ _ P (WordData.local _ _ _) D G).
Qed.
