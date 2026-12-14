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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall.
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
Import Degree CellVars WordData.
Import CellCall WordData.
Implicit Types (off db:N) (coef:v 64).

Definition dst := strlit "a".
Definition src := strlit "b".
Definition shift := strlit "s".
Definition bound := strlit "db".
Definition scalar := strlit "q".
Definition ix := strlit "i".
Definition lhs := strlit "ai".
Definition rhs := strlit "bi".
Definition product := strlit "p".
Definition name := strlit "fq_poly_submul".
Definition index := Op Add [ref shift;ref ix].
Definition target := address dst index.
Definition source := address src (ref ix).
Definition subtract := CellCall.assign lhs CellCall.sub [ref lhs;ref product].
Definition write := Seq (Store target (ref lhs)) (Assign Local ix (Op Add [ref ix;lit 1])).
Definition third := Dec lhs four (panLang.Load four target) (Seq subtract write).
Definition second := DecCall product four CellCall.mul [ref scalar;ref rhs] third.
Definition first := Dec rhs four (panLang.Load four source) second.
Definition cond := Cmp NotLower (ref bound) (ref ix).
Definition program := Dec ix One (lit 0) (Seq (While cond first) (panLang.Return (lit 0))).
Lemma code : routine guestFn_fq_poly_submul=program.
Proof. reflexivity. Qed.

Definition params a b coef off db s :=
 has dst a s /\ has src b s /\ data s scalar coef /\ has shift (W off) s /\ has bound (W db) s.
Definition position a off i s := has dst a s /\ has shift (W off) s /\ has ix (W i) s.
Definition position_at a b coef off db i s := params a b coef off db s /\ has ix (W i) s.
Lemma start a b coef off db i s : position_at a b coef off db i s->position a off i s.
Proof. intros [[A [_ [_ [B _]]]] H];exact (conj A (conj B H)). Qed.
Lemma at_slot a off i s : position a off i s -> gives s target (loc a (off+i)).
Proof. intros [D [B H]];apply addr;[exact D|apply add_n;[exact B|exact H]]. Qed.
Lemma set a off i s key v :
 key<>dst->key<>shift->key<>ix->position a off i s->position a off i (set_var key v s).
Proof.
 intros D B H [P [L S]];split;[|split];apply FrameFields.other;congruence.
Qed.
Lemma passed a off i s t : locals t=locals s->position a off i s->position a off i t.
Proof. unfold position,has;intros L A;rewrite L;exact A. Qed.
Lemma next a b coef off db s t i :
 params a b coef off db s->CellVars.apart [ix] s t->has ix (W i) t->position_at a b coef off db i t.
Proof.
 intros [D [B [V0 [L S]]]] H T. split;[|exact T].
 unfold params;repeat split;first [eapply (CellVars.except _ _ _ _ _ H);[cbn;intuition discriminate|eassumption]|
  eapply (CellVars.value _ _ _ _ _ H);[cbn;intuition discriminate|eassumption]].
Qed.
Definition difference coef v0 v1 v2 := exists v,
 LocalCall.value CellCall.mul [coef;v1] v /\ LocalCall.value CellCall.sub [v0;v] v2.
Lemma unique coef v0 v1 v2 v3 : difference coef v0 v1 v2->difference coef v0 v1 v3->v2=v3.
Proof.
 intros (v&H&K) (v1a&L&M).
 rewrite (LocalCall.unique _ _ _ _ pure_fq_mul H L) in K.
 exact (LocalCall.unique _ _ _ _ pure_fq_sub K M).
Qed.
Definition effect a off i (v : panSem.v 64->Prop) s r t :=
 r=None /\ has ix (W (i+1)) t /\
 limited (loc a (off+i)) 32 (memory s) (memory t) /\
 v (read (memory t) (loc a (off+i))).
