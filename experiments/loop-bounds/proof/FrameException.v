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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep NoReturn FrameStore FrameRefill.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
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

Definition erased m a x y w := write (write (halt_at m a x y) a 120 w) a 128 (W 0).
Inductive event m a : World->Prop :=
 | keep_gas x : event m a (write m a 160 x)
 | lose_gas x y w : event m a (erased m a x y w).
Definition mark m a c m1 :=
 exists w m0,event (move m a w) a m0 /\ m1=write m0 c 32 (W 1).
Definition fail_branch :=
 Seq (issue halt [ref err])
 (Seq (put ev 120 (Var Global empty)) (put ev 128 (lit 0))).
Definition decide_error :=
 If (Cmp NotEqual (ref err) (lit 1)) fail_branch (put ev 160 (ref err)).
Definition program :=
 Seq (issue refill [])
 (Seq decide_error (Seq (put cc 32 (lit 1)) (panLang.Return (lit 0)))).
Lemma code : FLOOKUP installed handler=binding guestFn_frame_exception.
Proof. vm_cast_no_check (eq_refl (binding guestFn_frame_exception)). Qed.
Lemma regs m a m1 : event m a m1->FrameFields.reg m1=FrameFields.reg m.
Proof. destruct 1;reflexivity. Qed.
Lemma mark_regs m a c m1 : mark m a c m1->FrameFields.reg m1=FrameFields.reg m.
Proof. intros (w&m0&H&->). exact (regs _ _ _ H). Qed.
Lemma error_case s a x t : proper s->ptr (image s) ev a->ptr (image s) empty x ->
 run decide_error s None t->event (image s) a (image t).
Proof.
 intros P A X E. destruct (compared _ _ _ _ _ _ _ _ E) as (w&z&W0&_&H).
 destruct (word_cmp _ _ _).
 - destruct (FrameStep.pair _ _ _ _ H) as (u&B&C).
   destruct (FrameCall.regular _ _ _ _ P B) as (vs&v&L&R&->).
   cbn [OPT_MMAP] in L. unfold gives in W0;rewrite W0 in L. injection L as <-.
   destruct (halted _ _ _ _ A R) as (y&Y).
   assert (I:ptr (image v) ev a) by (rewrite Y;exact A).
   assert (Q:ptr (image v) empty x) by (rewrite Y;exact X).
   destruct (saved (set_locals (locals s) v) ev 120 (Var Global empty) a x _ _ _ I Q C) as (h&G&_&D).
   assert (K:ptr (image h) ev a) by (rewrite G;exact I).
   destruct (stored h ev 128 _ a _ _ _ K (lit_ok h 0) D) as [_ [T _]].
   change (image h=write (image v) a 120 x) in G.
   rewrite T,G,Y. constructor.
 - destruct (stored s ev 160 _ a w _ _ A W0 H) as [_ [T _]]. rewrite T. constructor.
Qed.
Lemma finished_body s a c x t v : proper s->ptr (image s) ev a->ptr (image s) cc c->
 ptr (image s) empty x ->run program s (Some (panSem.Return v)) t ->
 mark (image s) a c (image t).
Proof.
 intros P A C X E.
 destruct (NoReturn.last (issue refill []) _ _ _ _ eq_refl E) as (u&H&G).
 destruct (regular _ _ _ _ P H) as (vs&h&V0&R&->). injection V0 as <-.
 destruct (refilled _ _ _ A R) as (w&Y).
 assert (L:ptr (image h) ev a) by (rewrite Y;exact A).
 assert (Q:ptr (image h) empty x) by (rewrite Y;exact X).
 set (s0:=set_locals (locals s) h) in *.
 assert (D:proper s0) by exact (FrameCall.after _ _ _ _ P R).
 destruct (NoReturn.last decide_error _ _ _ _ eq_refl G) as (u&B&F).
 pose proof (error_case _ _ _ _ D L Q B) as Z.
 change (event (image h) a (image u)) in Z. rewrite Y in Z.
 assert (J:ptr (image u) cc c) by (unfold ptr;rewrite (regs _ _ _ Z);exact C).
 destruct (saved u cc 32 _ c _ _ _ _ J (lit_ok u 1) F) as (u1&E1&_&T).
 destruct (LoopCases.ret _ _ _ _ _ (lit_ok u1 0) T) as [_ ->].
 exists w,(image u);split;[exact Z|exact E1].
Qed.

Theorem checked s a c x t v : proper s->ptr (image s) ev a->ptr (image s) cc c->
 ptr (image s) empty x ->returns s handler [v] t->mark (image s) a c (image t).
Proof.
 intros P A C X (z&p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code in L.
 cbn [binding guestFn_frame_exception] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U Y Z;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (finished_body u a c x _ _ P A C X E) end.
Qed.
