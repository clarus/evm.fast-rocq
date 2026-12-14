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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Implicit Types (c d x y:word 64).
(** Addresses and cells of a coefficient. No field arithmetic is assumed. *)
Definition StoreMap := word 64 -> word_lab 64.
Implicit Types (m n:StoreMap).
Definition four := Comb [One;One;One;One].
Definition assemble a b c d := panSem.RStruct [V a;V b;V c;V d].
Definition loc a i := plus a (i*32).
Definition read m a := assemble (theWord (m a)) (theWord (m (plus a 8)))
 (theWord (m (plus a 16))) (theWord (m (plus a 24))).
Definition pack a b c d :=
 w2n a+18446744073709551616*(w2n b+18446744073709551616*(w2n c+18446744073709551616*w2n d)).
Definition code4 m a := pack (theWord (m a)) (theWord (m (plus a 8)))
 (theWord (m (plus a 16))) (theWord (m (plus a 24))).
Lemma space a b c d : pack a b c d < 2^256.
Proof.
 pose proof (word_span a);pose proof (word_span b);pose proof (word_span c);pose proof (word_span d).
 unfold pack;lia.
Qed.
Lemma line m a : code4 m a<2^256.
Proof. apply space. Qed.
Lemma inject a b c d w x y (z:word 64) : pack a b c d=pack w x y z ->
 a=w /\ b=x /\ c=y /\ d=z.
Proof.
 pose proof (word_span a);pose proof (word_span b);pose proof (word_span c);pose proof (word_span d).
 pose proof (word_span w);pose proof (word_span x);pose proof (word_span y);pose proof (word_span z).
 unfold pack. intros H8. repeat split;apply word_eq_w2n;lia.
Qed.
Lemma decode m n a b : code4 m a=code4 n b->read m a=read n b.
Proof.
 intros A. destruct (inject _ _ _ _ _ _ _ _ A) as [B [C [D E]]].
 unfold read. rewrite B,C,D,E;reflexivity.
Qed.
Lemma quad v : shape_of v=four->exists a b c d,v=assemble a b c d.
Proof.
 destruct v as [w|vs|];try discriminate.
 destruct vs as [|[[w]| |] [|[[x]| |] [|[[y]| |] [|[[z]| |] [|]]]]];try discriminate;
   intro H;exists w,x,y,z;reflexivity.
Qed.
Lemma reading s e a v : WordData.gives s e a->eval s (panLang.Load four e)=Some v->
 v=read (memory s) a.
Proof.
 intros A E. cbn [eval] in E. unfold WordData.gives in A;rewrite A in E.
 cbn [four V ValWord is_wf_shape mem_load mem_load_f size_of_sh_with_ctxt] in E.
 repeat match type of E with context[if ?k then _ else _] => destruct k;try discriminate E end.
 change (Some (panSem.RStruct [Val (memory s a);Val (memory s (plus a 8));
   Val (memory s (plus (plus a 8) 8));Val (memory s (plus (plus (plus a 8) 8) 8))])=Some v) in E.
 injection E as <-. unfold read,assemble. rewrite !append.
 change (8+8) with 16;change (16+8) with 24.
 destruct (memory s a),(memory s (plus a 8)),(memory s (plus a 16)),(memory s (plus a 24));reflexivity.
Qed.
