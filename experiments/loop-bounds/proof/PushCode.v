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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances LastDigit ScratchArena BlockCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable ChargeGas CoreWrites FrameLocal BasicGas PaintEffect Buffer Quartet StoreFour Trap Scratch.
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

Definition cap := strlit "cap".
Definition ncap := strlit "ncap".
Definition ns := strlit "ns".
Definition valname := strlit "v".
Definition stack_push := strlit "stack_push".
Definition error := Raise exception (lit 3).
Definition times var0 n := Panop Mul [ref var0;lit n].
Definition save_stack := Seq (put ev 8 (ref ns)) (put ev 232 (ref ncap)).
Definition move_stack := Seq
 (issue (strlit "memcpy") [ref ns;field ev 8;times sp 32]) save_stack.
Definition alloc_stack := DecCall ns One (strlit "scratch_alloc") [times ncap 32] move_stack.
Definition clamp := If (Cmp Lower (lit 1024) (ref ncap)) (Assign Local ncap (lit 1024)) Skip.
Definition grow := Seq (If (Cmp NotLower (ref cap) (lit 1024)) error Skip)
 (Dec ncap One (times cap 2) (Seq clamp alloc_stack)).
Definition expand := If (Cmp NotLower (ref sp) (ref cap)) grow Skip.
Definition pos := Op Add [field ev 8;times sp 32].
Definition insert := Seq (Store pos (ref valname))
 (Seq (put ev 16 (Op Add [ref sp;lit 1])) (panLang.Return (lit 0))).
Definition tail := Seq (If (Cmp Equal (ref sp) (lit 1024)) error Skip) insert.
Definition code := Dec sp One (field ev 16) (Dec cap One (field ev 232) (Seq expand tail)).
Lemma eq : routine guestFn_stack_push=code.
Proof. reflexivity. Qed.
Lemma lookup : FLOOKUP installed stack_push=Witness.binding guestFn_stack_push.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_stack_push)). Qed.
Definition excludes fs a n := forall f,In f fs->forall w,covers f w->~Buffer.within a n w.
Definition storage fs a n := Buffer.area a n /\ excludes fs a n.
Definition pooled fs a := 32768<=w2n a /\ forall f,In f fs->forall w,covers f w->w2n a<=w2n w.
Definition stack m f := FrameStore.read m (exec f) 8.
Definition layout m f fs i n := i<=n /\ 1<=n<=1024 /\
 FrameStore.read m (exec f) 16=W i /\ FrameStore.read m (exec f) 232=W n /\
 storage (f::fs) (stack m f) (n*32) /\
 exists a,ptr m Scratch.arena a /\ pooled (f::fs) a.
Definition widened n := N.min (n*2) 1024.
Definition duplicate m a j i m1 :=
 FrameFields.reg m1=FrameFields.reg (Scratch.reserve m (Scratch.fresh a (j*32))) /\
 Buffer.limited (Scratch.fresh a (j*32)) (i*32) (mem m) (mem m1).
Definition update m f a j := change (change m f 8 a) f 232 (W j).
Inductive prepared m f i n : World->N->Prop :=
 | kept : i<n->prepared m f i n m n
 | grew a m1 : i=n->n<1024->ptr m Scratch.arena a->
    duplicate m a (widened n) i m1->
    prepared m f i n (update m1 f (Scratch.fresh a ((widened n)*32)) (widened n)) (widened n).
Definition inserted m f i m1 :=
 exists u0:World,FrameFields.reg u0=FrameFields.reg m /\
 Buffer.limited (plus (stack m f) (i*32)) 32 (mem m) (mem u0) /\
 m1=change u0 f 16 (W (i+1)).
Definition effect m f i n m1 :=exists (m2:World) j,prepared m f i n m2 j /\ inserted m2 f i m1.
Definition stuck m r m1 := exists v,r=Some (Exception exception v) /\ m1=m.
Definition success m f i n r m1 := stuck m r m1 \/
 (exists v,r=Some (panSem.Return v) /\ effect m f i n m1).
