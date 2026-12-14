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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances LastDigit ScratchArena BlockCode NormalBits.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushChecked JumpSlot JumpCheck ExpChecked SwapCode SwapWrite SwapRule SwapLimit DecodeByte BitCount SwapNext SwapMax.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).
Import FrameCongruence.
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall Grade GradeTable.
Implicit Types (l:Level) (k n:N).
Import ChargeGas.
Implicit Types (Q:World->list Pair->Prop).
Import CoreWrites.
Import FrameLocal.
From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields FrameChain FrameLocal WordData.
Implicit Types (i j:N).
Import Trap.
Import PushCode.

Import PushWorld.
Implicit Types (len:N).
Import SwapCode.
Implicit Types (e arg lhs rhs:exp 64).
Import SwapRule.
Import SwapLimit.
Import DecodeByte.
Import SwapNext.
Import SwapMax.

From Galette.cakeml.semantics Require Import ast.
Import asm panLang FrameCode FrameFields SwapLimit SwapMax.
Definition kname := strlit "k".
Definition qname := strlit "q".
Definition rname := strlit "r".
Definition mask := Op Xor [ref imm;lit 143].
Definition high := panLang.Shift Lsr (ref kname) (lit 4).
Definition low := Op And [ref kname;lit 15].
Definition up key := Op Add [ref key;lit 1].
Definition back := Op Sub [lit 29;ref qname].
Definition both e arg := Seq (Assign Local a_name e) (Assign Local b_name arg).
Definition choose := If (Cmp Lower (ref qname) (ref rname))
 (both (up qname) (up rname)) (both (up rname) back).
Definition program := Dec kname One mask (Dec qname One high (Dec rname One low
 (Dec a_name One (lit 0) (Dec b_name One (lit 0) (Seq choose finish))))).
Lemma bits i : i<256 -> w2n (word_xor (W i) (W 143))<256.
Proof.
 intros A. unfold word_xor;rewrite w2n_n2w,!natural by lia.
 assert (B:N.lxor i 143 < 2^8).
 { destruct (N.eq_dec (N.lxor i 143) 0) as [->|X];[lia|].
   apply N.log2_lt_pow2;[lia|]. pose proof (N.log2_lxor i 143).
   destruct (N.eq_dec i 0) as [->|Y];[reflexivity|].
   change (i<2^8) in A. apply N.log2_lt_pow2 in A. 2:lia. change (N.log2 143) with 7 in *. lia. }
 change (dimword 64) with (2^64). rewrite N.mod_small by lia;lia.
Qed.
Lemma xored s i : has imm (W i) s->gives s mask (word_xor (W i) (W 143)).
Proof. intros H. unfold gives,mask;cbn [eval OPT_MMAP lit ref];unfold has in H;rewrite H;reflexivity. Qed.
Lemma halves s w : has kname w s->w2n w<256->
 exists i j,i<16 /\ j<16 /\ gives s high (W i) /\ gives s low (W j).
Proof.
 intros A B. exists (w2n (word_lsr w 4)),(w2n (word_and w (W 15))).
 split;[rewrite BitCount.numeric;lia|]. split.
 - rewrite NormalBits.and_number. change (w2n (W 15)) with (N.ones 4).
   rewrite N.land_ones. change (2^4) with 16;apply N.mod_lt;lia.
 - rewrite !id_n. split;unfold gives;unfold has in A;cbn [high low eval OPT_MMAP lit ref];rewrite A;reflexivity.
Qed.
