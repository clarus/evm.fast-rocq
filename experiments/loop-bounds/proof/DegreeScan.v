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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars.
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
Implicit Types (m n:StoreMap).
Import FrameFields Quartet Buffer ByteView WordData.
Implicit Types (i j k len high level low count:N) (big:bool).
Import Degree CellVars.

Definition src := strlit "a".
Definition ix := strlit "i".
Definition lim := strlit "n".
Definition test := strlit "z".
Definition scan := strlit "fq_poly_deg".
Definition position s a i := has src a s /\ has ix (W i) s.
Definition cond := Cmp Lower (lit 0) (ref ix).
Definition down := Op Sub [ref ix;lit 1].
Definition branch := If (Cmp Equal (ref test) (lit 0)) (panLang.Return (ref ix)) Skip.
Definition ask := DecCall test One (strlit "is_zero_bytes") [address src (ref ix);lit 32] branch.
Definition step := Seq (Assign Local ix down) ask.
Definition sentinel := Op Sub [lit 0;lit 1].
Definition program := Dec ix One (ref lim) (Seq (While cond step) (panLang.Return sentinel)).
Lemma code : routine guestFn_fq_poly_deg=program.
Proof. reflexivity. Qed.
Definition outcome s a i r t := memory t=memory s /\
 ((r=None /\ position t a i /\ empty (memory s) (be s) a i) \/
  (r=Some (panSem.Return (V (W i))) /\ ~empty (memory s) (be s) a i)).
Lemma check s a i r t : proper s->position s a i->run ask s r t->outcome s a i r t.
Proof.
 intros P [A X] E. destruct (Unpack.binding_run _ _ _ _ _ _ _ _ P E) as (u&z&(vs&F&G)&Y).
 pose proof (addr s src _ a i A (var _ _ _ X)) as K.
 cbn [OPT_MMAP] in F;unfold gives in K;rewrite K in F;injection F as J;subst vs.
 destruct (ZeroScan.spec (loc a i) _ _ _ G) as [M [[-> T]|[-> T]]];
 destruct Y as [(v&h&V0&_&H&->)|(B&_)];try contradiction;injection V0 as V0;subst v.
 - set (s0:=Meter.later s test (V (W 1)) u) in *.
   assert (D:has test (W 1) s0) by apply WordData.local.
   pose proof (eq_n _ _ _ 1 0 (var _ _ _ D) (lit_ok s0 0) ltac:(lia) ltac:(lia)) as L.
   destruct (LoopCases.skip _ _ _ (Unpack.choice _ _ _ _ _ _ _ L H)) as [-> ->].
   split;[exact M|left]. split;[reflexivity|split;[|exact T]].
   split;apply FrameFields.save;try discriminate;apply FrameFields.other;[discriminate|exact A|discriminate|exact X].
 - set (s0:=Meter.later s test (V (W 0)) u) in *.
   assert (D:has test (W 0) s0) by apply WordData.local.
   assert (X0:has ix (W i) s0) by (apply FrameFields.other;[discriminate|exact X]).
   pose proof (eq_n _ _ _ 0 0 (var _ _ _ D) (lit_ok s0 0) ltac:(lia) ltac:(lia)) as L.
   destruct (LoopCases.ret _ _ _ _ _ (var _ _ _ X0) (Unpack.choice _ _ _ _ _ _ _ L H)) as [-> ->].
   split;[exact M|right;split;[reflexivity|exact T]].
Qed.
Lemma advance s a i r t : proper s->position s a i->0<i<=13 ->run step s r t->
 outcome s a (i-1) r t.
Proof.
 intros P [A X] B E.
 pose proof (WordData.sub_n _ _ _ _ _ (var _ _ _ X) (lit_ok s 1) ltac:(lia) ltac:(lia)) as K.
 pose proof (LoopCases.sequence _ _ _ _ _ _ _ K E) as H.
 set (s0:=set_var ix (V (W (i-1))) s) in *.
 assert (Y:position s0 a (i-1)) by (split;[apply FrameFields.other;[discriminate|exact A]|apply WordData.local]).
 exact (check s0 a _ _ _ P Y H).
Qed.
