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
From Candidate.Round Require Import Mapped Charge Progress WordData Contract Invoke Carried AtZero JumpStep MergeMove Meter Scoped Walks HeaderRange MergeInner MergeClip.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition merge p := stage leftName mid (stage mid rightName p).
Definition inside := below leftName lim.
Definition outside := below width lim.
Definition window s := (exists a,has leftName (W a) s /\ a<2^63) /\
   (exists w,has width (W w) s /\ 0<w<=2^63).
Lemma higher a w : a<2^63 -> ReachGuard.index true (W a)<ReachGuard.index true w ->
 a<w2n w<2^63.
Proof.
 intros A H. rewrite (signed_index (W a)) in H by (rewrite natural by lia;lia). rewrite natural in H by lia.
 destruct (N.le_gt_cases (2^63) (w2n w)) as [B|B].
 - unfold ReachGuard.index in H. change (2^63) with 9223372036854775808 in B.
   rewrite (proj2 (N.leb_le _ _) B) in H. pose proof (word_span w);lia.
 - rewrite signed_index in H by assumption;lia.
Qed.
Lemma boundary p i n w s t :
 sets leftName rightName p -> MergeClip.fields n w s -> has leftName (W i) s ->
 i<n -> n<2^63 -> 0<w<=2^63 -> evaluate (merge p,s)=(None,t) ->
 exists a,has leftName (W a) t /\ i<a /\ a<2^63.
Proof.
 intros A F H J L P E.
 destruct (MergeClip.progress leftName mid _ n w i s t ltac:(lia) ltac:(lia)
   ltac:(discriminate) ltac:(discriminate) F H E) as (u&v&Q&D&Y&->).
 destruct (MergeClip.progress mid rightName _ n w (N.min (i+w) n) _ _ ltac:(lia) ltac:(lia)
   ltac:(discriminate) ltac:(discriminate) Q D Y) as (r&z&Q'&D'&Y'&->).
 exists (N.min (N.min (i+w) n+w) n);split;[|lia].
 apply returned;[discriminate|apply returned;[discriminate|exact (A _ _ Y' _ D')]].
Qed.
Lemma middle p b :
 sets leftName rightName p -> motion unitUp width (merge p)=Some false ->
 Meter.finite (merge p) b ->
 scoped window (While inside (merge p)) (2^63*(1+b)).
Proof.
 intros A M B. apply (Scoped.loop _ window _ _ (fun s=>2^63-number leftName s));[intros;split;[assumption|lia]| |exact B].
 intros s C [(i&X&L) (w&U&J)] G _.
 destruct (ReachGuard.test true _ _ _ G) as [a [z [H [Y D]]]].
 change (has leftName a s) in H. change (has lim z s) in Y.
 unfold has in H,X;rewrite X in H;injection H as H;subst a.
 pose proof (higher _ _ L D) as [S N].
 rewrite (numeric _ _ _ X),natural by lia. split;[lia|].
 intros t [_ (r&E&R)] _.
 destruct (MotionProof.sound _ _ _ _ M _ (dec_clock s) r t U E
   ltac:(destruct r as [[]|];try contradiction;exact I)) as [-> T].
 assert (F:MergeClip.fields (w2n z) w (dec_clock s)) by (split;[rewrite id_n;exact Y|exact U]).
 destruct (boundary _ _ _ _ (dec_clock s) _ A F X S N J E) as (h&B'&K&V).
 split;[split;[exists h;auto|exists w;auto]|rewrite (numeric _ _ _ B'),natural by lia;lia].
Qed.
