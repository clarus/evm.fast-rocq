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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushChecked JumpSlot JumpCheck ExpChecked SwapCode SwapWrite SwapRule SwapLimit.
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

Definition small v := exists i,i<256 /\ v=V (W i).
Lemma width e s v : eval s (Op And [e;lit 255])=Some v->small v.
Proof.
 cbn [eval OPT_MMAP lit]. destruct (eval s e) as [[[w]| | ]|];try discriminate.
 intro H. change (Some (V (word_and w (W 255)))=Some v) in H. injection H as <-.
 exists (w2n (word_and w (W 255)));split;[|rewrite id_n;reflexivity].
 rewrite NormalBits.and_number. change (w2n (W 255)) with (N.ones 8).
 rewrite N.land_ones. change (2^8) with 256. apply N.mod_lt;lia.
Qed.
Lemma decode_lookup : FLOOKUP installed decode=Witness.binding guestFn_decode_single.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_decode_single)). Qed.
Lemma immediate_lookup : FLOOKUP installed code_imm=Witness.binding guestFn_code_imm.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_code_imm)). Qed.
Lemma decoded s vs v t : from s decode vs (Some (panSem.Return v)) t->small v.
Proof.
 intros (p&loc&ret&A&E&_).
 unfold lookup_code in A;rewrite decode_lookup in A.
 cbn [Witness.binding guestFn_decode_single] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as U V0 J. subst p loc ret.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)].
 - destruct (FrameFields.fork _ _ _ _ _ _ Y) as (w&_&G);destruct (negb _).
   + destruct (Unpack.leave _ _ _ _ G) as (a0&X&D&_);injection D as <-;exact (width _ _ _ X).
   + contradiction (W (proj1 (LoopCases.skip _ _ _ G))).
 - destruct (Unpack.separate _ _ _ _ _ F) as [[_ H]|(h&H&_)];destruct (GradeRules.raised _ _ _ _ _ H) as (val&T&_);discriminate.
Qed.
Lemma read_byte s e v : eval s (LoadByte e)=Some v->small v.
Proof.
 cbn [eval]. destruct (eval s e) as [[[w]| | ]|];try discriminate.
 destruct (mem_load_byte _ _ _ _) as [x|];try discriminate. intro H;injection H as <-.
 exists (w2n x). split;[exact (w2n_lt x)|reflexivity].
Qed.
Lemma immediate s vs v t : from s code_imm vs (Some (panSem.Return v)) t->small v.
Proof.
 intros (p&loc&ret&A&E&_). unfold lookup_code in A;rewrite immediate_lookup in A.
 cbn [Witness.binding guestFn_code_imm] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as U V0 J. subst p loc ret.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v1&h&_&_&K&_).
 destruct (Unpack.separate _ _ _ _ _ K) as [[W Y]|(u&Y&F)].
 - destruct (FrameFields.fork _ _ _ _ _ _ Y) as (w&_&G);destruct (negb _).
   + destruct (Unpack.leave _ _ _ _ G) as (a0&X&D&_);injection D as <-;exact (read_byte _ _ _ X).
   + contradiction (W (proj1 (LoopCases.skip _ _ _ G))).
 - destruct (LoopCases.ret _ _ _ _ _ (lit_ok u 0) F) as [D _];injection D as ->.
   exists 0;split;[lia|reflexivity].
Qed.
Lemma data : (ExpChecked.common code_imm,ExpChecked.common decode)=(Some Open,Some Open).
Proof. vm_cast_no_check (eq_refl (Some Open,Some Open)). Qed.
