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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards Affine Access WordData ScratchArena Cyclic SavedLists RecordIO Walker.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Implicit Types (base adr:word 64).
Definition payload := strlit "payload".
Definition resume := strlit "after".
Definition anchor := strlit "rec".
Definition assign3 :=
 Seq (Assign Local top (ref anchor))
 (Seq (Assign Local pos (ref payload))
 (Assign Local stop (ref resume))).
Definition descend :=
 DecCall anchor One ScratchArena.name [lit 24]
 (save3 anchor resume stop top assign3).
Lemma commit base n adr d i j f s b (R:Result) :
 proper s -> stack s base n adr f (d+1) ->
 has go (W 1) s -> has anchor adr s -> has payload (plus base j) s -> has resume (plus base f) s ->
 j<=f -> potential base j < potential base i ->
 cert s assign3 b (advance base n (watch base i d)) R.
Proof.
 intros C K G A J F L D. eapply (write_local _ _ _ (V adr));[exact A|].
 eapply (write_local _ _ _ (V (plus base j)));[apply fresh_scope;[discriminate|exact J]|].
 eapply (assign _ _ _ _ (V (plus base f)));[do 2 (apply fresh_scope;[discriminate|]);exact F|].
 apply (move base n j f adr (d+1));[|unfold watch;lia].
 split;[exact C|]. split;[assumption|]. split;[exact K|].
 cbn [set_kvar]. repeat split;repeat first [apply local|apply fresh_scope;[discriminate|]|exact G].
Qed.
Theorem push_frame base n adr d i j f e s (R:Result) :
 frame base n i e adr d s -> has payload (plus base j) s -> has resume (plus base f) s ->
 j<=f -> f<=e -> potential base j < potential base i ->
 cert s descend 2 (advance base n (watch base i d)) R.
Proof.
 intros (P&K&S&G&I&E&T) J F L B D.
 eapply (Invoke.call _ _ _ 1 0);[exact (ScratchArena.call_price s P)|].
 intros v t (C&M&w&A&->&H).
 apply Walker.after_scope;try discriminate.
 set (m:=set_var anchor (V (next w)) (set_locals (locals s) t)).
 eapply (store3 m (next w) (plus base f) (plus base e) adr).
 - exact C.
 - apply local.
 - apply fresh_scope;[discriminate|exact F].
 - apply fresh_scope;[discriminate|exact E].
 - apply fresh_scope;[discriminate|exact T].
 - intros X. apply (commit base n (next w) d i j f).
   + exact C.
   + unfold stack. change (links (save (memory t) (next w) (plus base f) (plus base e) adr)
      base n (floor t) (next w) f (d+1)).
     rewrite M,(at_floor _ _ H). exact (push s base n adr f e d w S A X B).
   + change (has go (W 1) m);apply fresh_scope;[discriminate|exact G].
   + change (has anchor (next w) m);apply local.
   + change (has payload (plus base j) m);apply fresh_scope;[discriminate|exact J].
   + change (has resume (plus base f) m);apply fresh_scope;[discriminate|exact F].
   + exact L.
   + exact D.
Qed.
Theorem jump base n adr d i f e s b (R:Result) : frame base n i e adr d s ->
 has resume (plus base f) s -> f<=e -> potential base f < potential base i ->
 cert s (Assign Local pos (ref resume)) b (advance base n (watch base i d)) R.
Proof.
 intros (P&K&S&G&I&E&T) F L D. eapply (assign _ _ _ _ (V (plus base f)));[exact F|].
 apply (move base n f e adr d);[|unfold watch;lia].
 split;[exact P|]. split;[exact L|]. split;[exact S|].
 cbn [set_kvar]. repeat split;first [apply local|apply fresh_scope;[discriminate|assumption]].
Qed.
