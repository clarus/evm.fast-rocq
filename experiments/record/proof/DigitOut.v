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
From Candidate.Round Require Import Mapped WordData Contract Invoke Iteration Cyclic ZeroProduct ZeroCalls NormalBits ShiftMask RecordIO DigitStore DivideData.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (a b c d w:word 64).
Definition ptr := strlit "p".
Definition emitted s w (v:v 64) t := globals t=globals s /\ digits w t.
Lemma four_shape v : shape_of (a:=64) v=components ->
 exists a b c d,v=four a b c d.
Proof.
 destruct v as [u|vs|];try discriminate.
 destruct vs as [|a [|b [|c [|d [|e vs]]]]];try discriminate.
 destruct a as [[a]| | ],b as [[b]| | ],c as [[c]| | ],d as [[d]| | ];try discriminate.
 intros;exists a,b,c,d;reflexivity.
Qed.
Lemma shift_out s t w v : globals t=globals s -> digits w t -> emitted s w v (empty_locals t).
Proof. intros G D;split;[exact G|exact D]. Qed.
Lemma finished s a b c d w : four a b c d<>zero ->
 emitted s w (V (W 0)) (empty_locals (save a b c d w s)).
Proof.
 intros K. apply shift_out;[reflexivity|exact (packed a b c d w s K)].
Qed.
Lemma store s a b c d w : proper s -> contains s da (four a b c d) -> has ptr w s ->
 four a b c d<>zero ->
 cert s (routine guestFn_u256_to_digits) 0 (fun _=>True) (emitted s w).
Proof.
 intros P A W0 K. unfold contains,da in A;unfold ptr in W0.
 cbn [routine guestFn_u256_to_digits body].
 eapply RecordIO.store with (a:=w) (w:=cut a);
 [exact P|exact W0|apply and_e;[unfold gives;cbn [eval written set_memory locals];rewrite A;reflexivity|reflexivity]|]. intros _.
 eapply RecordIO.store with (a:=plus w 8) (w:=high a);
 [exact P|apply WordData.add;[exact W0|reflexivity]|apply DigitStore.right;[unfold gives;cbn [eval written set_memory locals];rewrite A;reflexivity]|]. intros _.
 eapply RecordIO.store with (a:=plus w 16) (w:=cut b);
 [exact P|apply WordData.add;[exact W0|reflexivity]|apply and_e;[unfold gives;cbn [eval written set_memory locals];rewrite A;reflexivity|reflexivity]|]. intros _.
 eapply RecordIO.store with (a:=plus w 24) (w:=high b);
 [exact P|apply WordData.add;[exact W0|reflexivity]|apply DigitStore.right;[unfold gives;cbn [eval written set_memory locals];rewrite A;reflexivity]|]. intros _.
 eapply RecordIO.store with (a:=plus w 32) (w:=cut c);
 [exact P|apply WordData.add;[exact W0|reflexivity]|apply and_e;[unfold gives;cbn [eval written set_memory locals];rewrite A;reflexivity|reflexivity]|]. intros _.
 eapply RecordIO.store with (a:=plus w 40) (w:=high c);
 [exact P|apply WordData.add;[exact W0|reflexivity]|apply DigitStore.right;[unfold gives;cbn [eval written set_memory locals];rewrite A;reflexivity]|]. intros _.
 eapply RecordIO.store with (a:=plus w 48) (w:=cut d);
 [exact P|apply WordData.add;[exact W0|reflexivity]|apply and_e;[unfold gives;cbn [eval written set_memory locals];rewrite A;reflexivity|reflexivity]|]. intros _.
 eapply RecordIO.store with (a:=plus w 56) (w:=high d);
 [exact P|apply WordData.add;[exact W0|reflexivity]|apply DigitStore.right;[unfold gives;cbn [eval written set_memory locals];rewrite A;reflexivity]|]. intros _.
 eapply Contract.done;[apply lit_ok|]. exact (finished s a b c d w K).
Qed.
Definition name := strlit "u256_to_digits".
Lemma aim s e f w v : proper s -> gives s e w -> read s f v -> v<>zero ->
 target s name [e;f] 0 (emitted s w).
Proof.
 intros C U H K. apply target_ok;[exact C|].
 intros args p loc ret E L. cbn [OPT_MMAP] in E. unfold gives in U;unfold read in H;rewrite U,H in E.
 injection E as E;subst args. unfold lookup_code,name in L;rewrite code_u256_to_digits in L.
 change (binding guestFn_u256_to_digits) with (Some ([(ptr,One);(da,components)],(routine guestFn_u256_to_digits,One))) in L;cbn beta iota in L.
 destruct (_ && _)%bool eqn:B in L;[|discriminate L].
 apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M.
 assert (D:shape_of v=components).
 { repeat match goal with J : list.LIST_REL _ (_::_) _ |- _ => inversion J;clear J;subst end;cbn [snd] in *;congruence. }
 destruct (four_shape _ D) as (a&b&c&d&->).
 injection L as Q T Y;subst.
 eapply refine_result;[eapply store with (w:=w) (a:=a) (b:=b) (c:=c) (d:=d);[exact C|reflexivity|reflexivity|exact K]|auto|].
 intros r t [F P];split;[exact F|exact P].
Qed.
