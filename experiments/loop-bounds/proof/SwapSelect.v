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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch PushCode PushWorld PushChecked JumpSlot JumpCheck ExpChecked SwapCode SwapWrite SwapRule SwapLimit DecodeByte BitCount SwapNext SwapMax SwapDigits.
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
Import SwapDigits.

Definition digits s i j := has qname (W i) s /\ has rname (W j) s.
Lemma other s i j key v : key<>qname->key<>rname->digits s i j ->digits (set_var key v s) i j.
Proof.
 intros P Q0 [A B]. split;apply FrameFields.other;[congruence|exact A|congruence|exact B].
Qed.
Definition result s r t := r=None /\ pair t /\ image t=image s.
Lemma twice s i j e arg r t : i<256->j<256->gives s e (W i)->
 gives (set_var a_name (V (W i)) s) arg (W j)->run (SwapDigits.both e arg) s r t->result s r t.
Proof.
 intros A B K L E. pose proof (LoopCases.sequence _ _ _ _ _ _ _ K E) as H.
 destruct (LoopCases.set _ _ _ _ _ _ L H) as [-> ->]. split;[reflexivity|split;[|reflexivity]].
 exists i,j;split;[exact A|split;[exact B|]]. split;[apply FrameFields.other;[discriminate|apply WordData.local]|apply WordData.local].
Qed.
Lemma raised s key n : has key (W n) s->gives s (up key) (W (n+1)).
Proof. intro H. exact (add_n _ _ _ _ _ (var _ _ _ H) (lit_ok s 1)). Qed.
Lemma selected s i j r t : i<16->j<16->digits s i j->run choose s r t->result s r t.
Proof.
 intros A B [X Y] E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&U);destruct (negb _).
 - refine (twice s (i+1) (j+1) _ _ _ _ ltac:(lia) ltac:(lia) (raised _ _ _ X) _ U).
   apply raised. apply FrameFields.other;[discriminate|exact Y].
 - refine (twice s (j+1) (29-i) _ _ _ _ ltac:(lia) ltac:(lia) (raised _ _ _ Y) _ U).
   apply sub_n;[apply lit_ok|apply var,FrameFields.other;[discriminate|exact X]|lia|lia].
Qed.
Lemma setup s i r t : i<256 ->has imm (W i) s ->run program s r t->
 exists u,pair u /\ image u=image s /\ proper u=proper s /\
 (exists h,run finish u r h /\ image t=image h).
Proof.
 intros I X E. destruct (LoopCases.scope _ _ _ _ _ _ _ _ (xored _ _ X) E) as (h1&K1&->).
 set (w:=word_xor (W i) (W 143)) in *. set (s0:=set_var kname (V w) s) in *.
 destruct (halves s0 w (WordData.local _ _ _) (bits _ I)) as (j&k&B&C&Y&_).
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ Y K1) as (h2&K2&->).
 set (s1:=set_var qname (V (W j)) s0) in *.
 assert (Z:has kname w s1) by (apply FrameFields.other;[discriminate|apply WordData.local]).
 destruct (halves s1 w Z (bits _ I)) as (j1&k1&_&D&_&R).
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ R K2) as (h3&K3&->).
 set (s2:=set_var rname (V (W k1)) s1) in *.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s2 0) K3) as (h4&K4&->).
 set (s3:=set_var a_name (V (W 0)) s2) in *.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s3 0) K4) as (h5&K5&->).
 set (s4:=set_var b_name (V (W 0)) s3) in *.
 assert (J:digits s4 j k1).
 { apply other;[discriminate|discriminate|]. apply other;[discriminate|discriminate|].
   split;[apply FrameFields.other;[discriminate|apply WordData.local]|apply WordData.local]. }
 destruct (LoopCases.seq _ _ _ _ _ (fun z u T=>proj1 (selected _ _ _ _ _ B D J T)) K5) as (u&G&H).
 destruct (selected _ _ _ _ _ B D J G) as [_ [W0 M]].
 exists u;split;[exact W0|split;[exact M|split;[|exists h5;split;[exact H|reflexivity]]]].
 destruct (FrameFields.fork _ _ _ _ _ _ G) as (w1&_&U);destruct (negb _);
 destruct (Unpack.separate _ _ _ _ _ U) as [[W Y0]|(h&Y0&F)];try contradiction;
 destruct (Unpack.setting _ _ _ _ _ F) as (val&_&_&->);
 destruct (Unpack.setting _ _ _ _ _ Y0) as (val1&_&_&->);reflexivity.
Qed.
