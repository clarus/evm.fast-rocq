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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances CrossShift.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields NoReturn.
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
From Galette.cakeml.semantics Require Import ast.
Import asm panLang FrameCode FrameFields.
Implicit Types (k i j n:N).

Definition src := strlit "x".
Definition count := strlit "n".
Definition bits := strlit "bit_length64".
Definition shift i := panLang.Shift Lsr (ref src) (lit i).
Definition block i :=
 If (nz (shift i)) (Seq (Assign Local count (Op Add [ref count;lit i]))
   (Assign Local src (shift i))) Skip.
Definition answer := panLang.Return (Op Add [ref count;ref src]) : prog 64.
Definition code := Dec count One (lit 0)
 (Seq (block 32) (Seq (block 16) (Seq (block 8) (Seq (block 4)
 (Seq (block 2) (Seq (block 1) answer)))))).
Lemma lookup : FLOOKUP installed bits=binding guestFn_bit_length64.
Proof. vm_cast_no_check (eq_refl (binding guestFn_bit_length64)). Qed.
Lemma shr s w i : i<64 -> has src w s ->gives s (shift i) (word_lsr w i).
Proof.
 intros A G. unfold gives,shift. cbn [eval lit ref]. unfold has in G;rewrite G.
 cbn [ValWord]. rewrite w2n_n2w,N.mod_small by (change (i<2^64);lia).
 unfold wordLang.word_sh. change (dimindex 64) with 64.
 rewrite (proj2 (N.leb_gt 64 i) A),Bool.andb_false_r. reflexivity.
Qed.
Lemma numeric w i : w2n (word_lsr w i)=w2n w/2^i.
Proof.
 rewrite word_lsr_n2w_div,w2n_n2w. change (dimword 64) with (2^64).
 apply N.mod_small. eapply N.le_lt_trans;[|exact (word_span w)]. apply N.Div0.div_le_upper_bound.
 pose proof (N.pow_nonzero 2 i ltac:(lia));nia.
Qed.
Definition sized i s := exists x y,has src x s /\ has count y s /\ w2n x<2^i /\ w2n y+i<=64.
Lemma reduced i s t : i<64 ->sized (i+i) s->run (block i) s None t->sized i t.
Proof.
 intros A (x&y&X&Y&B&C) E.
 pose proof (shr _ _ _ A X) as D. rewrite N.pow_add_r in B.
 destruct (nonzero_case _ _ _ _ _ _ E) as [[F H]|(w&F&N&H)].
 - destruct (LoopCases.skip _ _ _ H) as [_ ->].
   unfold gives in D,F. rewrite D in F. assert (G:word_lsr x i=W 0) by (unfold V,ValWord in F;congruence).
   pose proof (numeric x i) as L. rewrite G in L. change (0=w2n x/2^i) in L.
   exists x,y;split;[exact X|split;[exact Y|split;[|lia]]].
   pose proof (N.pow_nonzero 2 i ltac:(lia)) as K.
   pose proof (N.div_mod (w2n x) (2^i) K). pose proof (N.mod_lt (w2n x) (2^i) K);nia.
 - pose proof (LoopCases.sequence _ _ _ _ _ _ _
     (WordData.add _ _ _ _ _ (var _ _ _ Y) (lit_ok s i)) H) as R.
   set (y1:=plus y i).
   set (u:=set_var count (V y1) s).
   assert (U:has src x u) by (apply FrameFields.other;[discriminate|exact X]).
   destruct (LoopCases.set _ _ _ _ _ _ (shr _ _ _ A U) R) as [_ ->].
   exists (word_lsr x i),y1;split;[apply WordData.local|split].
   + apply FrameFields.other;[discriminate|apply WordData.local].
   + split.
     * rewrite numeric. apply N.Div0.div_lt_upper_bound;exact B.
     * unfold y1;rewrite Cyclic.small_add by lia;lia.
Qed.

Definition small v0 k := exists w,v0=V w /\ w2n w<=k.
Lemma peel i p s v t : i<64 -> sized (i+i) s ->
 run (Seq (block i) p) s (Some (panSem.Return v)) t ->
 exists u,sized i u /\ run p u (Some (panSem.Return v)) t.
Proof.
 intros A S E. destruct (NoReturn.last (block i) _ _ _ _ eq_refl E) as (u&B&C).
 exists u;split;[exact (reduced _ _ _ A S B)|exact C].
Qed.
Lemma bounded s v t w : has src w s ->run code s (Some (panSem.Return v)) t ->small v 64.
Proof.
 intros X E. destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) E) as (u&B&_).
 set (s0:=set_var count (V (W 0)) s) in *.
 assert (S:sized 64 s0).
 { exists w,(W 0);split;[apply FrameFields.other;[discriminate|exact X]|].
   split;[apply WordData.local|split;[apply word_span|reflexivity]]. }
 destruct (peel 32 _ _ _ _ ltac:(lia) S B) as (s1&H1&B1).
 destruct (peel 16 _ _ _ _ ltac:(lia) H1 B1) as (s2&H2&B2).
 destruct (peel 8 _ _ _ _ ltac:(lia) H2 B2) as (s3&H3&B3).
 destruct (peel 4 _ _ _ _ ltac:(lia) H3 B3) as (s4&H4&B4).
 destruct (peel 2 _ _ _ _ ltac:(lia) H4 B4) as (s5&H5&B5).
 destruct (peel 1 _ _ _ _ ltac:(lia) H5 B5) as (s6&(a&b&A&C&P&Q)&B6).
 destruct (LoopCases.ret _ _ _ _ _ (WordData.add _ _ _ _ _ (var _ _ _ C) (var _ _ _ A)) B6) as [T _].
 injection T as T. subst v. exists (word_add b a);split;[reflexivity|].
 unfold word_add;rewrite w2n_n2w. change (dimword 64) with (2^64). rewrite N.mod_small by lia;lia.
Qed.
Theorem spec s args v t : from s bits args (Some (panSem.Return v)) t ->small v 64.
Proof.
 intros (p&loc&ret&A&F&_). unfold lookup_code in A;rewrite lookup in A.
 cbn [binding guestFn_bit_length64] in A. destruct (_ && _)%bool eqn:B in A;[|discriminate A].
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M. cbn [params] in M.
 destruct args as [|[[w]| |] [|v1 vs]];repeat match goal with
 | L:list.LIST_REL _ (_::_) _ |- _ => inversion L;clear L;subst end;
 try solve [discriminate|inversion M|match goal with H:list.LIST_REL _ nil (_::_) |- _=>inversion H end].
 injection A as U V0 T. subst p loc ret.
 match type of F with run _ ?u _ _ =>exact (bounded u _ _ w eq_refl F) end.
Qed.
