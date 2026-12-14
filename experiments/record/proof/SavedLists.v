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
From Candidate.Round Require Import Mapped WordData Contract Iteration ScratchArena Cyclic.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Definition Mem := word 64 -> word_lab 64.
Implicit Types (m:Mem) (base addr prev old x y:word 64).
Definition floor s :=
 match FLOOKUP (globals s) arena with
 | Some (Val (Word w))=>w2n w | _=>0 end.
Lemma at_floor s old : here s arena old -> floor s=w2n old.
Proof. unfold here,floor;intros H;rewrite H;reflexivity. Qed.
Inductive links m base n low : word 64 -> N -> N -> Prop :=
| nil_saved e : e<=n -> links m base n low (W 0) e 0
| cell addr e prev f d :
  low<=w2n addr -> w2n addr+24<2^64 -> addr<>W 0 ->
  m addr = Word (plus base e) ->
  m (plus addr 8) = Word (plus base f) ->
  m (plus addr 16) = Word prev ->
  e<=f -> links m base n low prev f d ->
  links m base n low addr e (d+1).
Definition stack s base n addr e d := links (memory s) base n (floor s) addr e d.
Lemma valid_end s base n addr e d : stack s base n addr e d -> e<=n.
Proof. unfold stack;intros H;induction H;lia. Qed.
Lemma lift m base n low addr e d : links m base n low addr e d ->
 forall m' low', low'<=low ->
 (forall x,low<=w2n x -> m' x=m x) -> links m' base n low' addr e d.
Proof.
 intros H;induction H;intros m' z B K.
 - constructor;assumption.
 - eapply cell;[lia|assumption|assumption| | | |eassumption|apply IHlinks;assumption].
   + rewrite K by lia;exact H2.
   + rewrite K;[exact H3|rewrite small_add by lia;lia].
   + rewrite K;[exact H4|rewrite small_add by lia;lia].
Qed.
Lemma preserved s t base n addr e d : still s t -> stack s base n addr e d ->
 stack t base n addr e d.
Proof. intros [M G]. unfold stack,floor;rewrite M,G;auto. Qed.
Definition save m addr x y prev : Mem :=
 ((plus addr 16) =+ Word prev) (((plus addr 8) =+ Word y) ((addr =+ Word x) m)).
Lemma safe m addr x y prev : w2n addr+24<2^64 ->
 save m addr x y prev addr=Word x /\ save m addr x y prev (plus addr 8)=Word y /\
 save m addr x y prev (plus addr 16)=Word prev /\
 forall z, w2n addr+24<=w2n z -> save m addr x y prev z=m z.
Proof.
 intros L. pose proof (small_add addr 8 ltac:(lia)) as A.
 pose proof (small_add addr 16 ltac:(lia)) as B.
 unfold save,UPDATE. repeat split;intros;
 repeat match goal with |- context[if decide ?C then _ else _] =>
   let E:=fresh "E" in let D:=fresh "D" in destruct (decide C) as [E|D];[try (apply (f_equal w2n) in E;lia)|try congruence]
 end; reflexivity.
Qed.
Lemma push s base n addr e f d old :
 stack s base n addr f d -> here s arena old ->
 mapped (next old) -> e<=f ->
 links (save (memory s) (next old) (plus base e) (plus base f) addr)
   base n (w2n (next old)) (next old) e (d+1).
Proof.
 intros K H M B.
 pose proof (below _ M) as L. pose proof (word_span old).
 assert (X : w2n (next old)+24<2^64) by lia.
 destruct (safe (memory s) (next old) (plus base e) (plus base f) addr X) as (A&C&D&E).
 assert (Z:next old<>W 0).
 { unfold mapped,lo in M. intro J;rewrite J in M. change (w2n (W 0)) with 0 in M;lia. }
 eapply cell;[reflexivity|exact X|exact Z|exact A|exact C|exact D|assumption|].
 unfold stack in K. rewrite (at_floor _ _ H) in K.
 eapply lift;[exact K|lia|intros z P;apply E;lia].
Qed.
