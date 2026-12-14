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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke ZeroProduct ZeroCalls Carried AtZero.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition test := Cmp Equal (ref nz) (lit 0).
Definition starts s := proper s /\ loaded s /\ exists w,has ix w s.
Definition remaining a := if a=?0 then 1 else 1+(2^64-a).
Definition fuel s := if number nz s=?0 then remaining (number ix s) else 0.
Lemma next (w:word 64) : w2n w<>0 ->
 remaining (w2n (word_add w (W 1)))<remaining (w2n w).
Proof.
 intros P. pose proof (word_span w) as B. unfold remaining.
 destruct (N.eq_dec (w2n w) last) as [E|D].
 - assert (Z:w2n (word_add w (W 1))=0).
   { rewrite <- (id_n w),E;reflexivity. }
   rewrite Z,E;reflexivity.
 - assert (A:w2n w<last) by (unfold last in *;lia).
   pose proof (ReachGuard.advance false w A) as G.
   change (w2n (word_add w (W 1))=w2n w+1) in G.
   rewrite G. rewrite (proj2 (N.eqb_neq _ _) P), (proj2 (N.eqb_neq (w2n w+1) 0) ltac:(lia));lia.
Qed.
Lemma on s : enabled test s -> fuel s=remaining (number ix s).
Proof.
 intros (v&E&B&_). cbn [test eval ref lit] in E.
 destruct (FLOOKUP (locals s) nz) as [[[w]| | ]|] eqn:A;try discriminate E.
 change (Some (ValWord (if word_cmp Equal w (n2w 0) then n2w 1 else n2w 0))=Some (ValWord v)) in E.
 rewrite eqw in E. change (w2n (n2w 0:word 64)) with 0 in E.
 unfold fuel. rewrite (numeric _ _ _ A). destruct (w2n w=?0);[reflexivity|].
 injection E as E;subst;discriminate B.
Qed.
Lemma carries p s r t : keeps den p -> motion unitUp ix p=Some true -> closed p ->
 starts s -> enabled test s -> evaluate (p,dec_clock s)=(r,t) -> stays r ->
 starts t /\ fuel t<fuel s.
Proof.
 intros F M K [C [D [w I]]] G E R.
 destruct (MotionProof.sound _ _ _ _ M w (dec_clock s) r t I E
  ltac:(destruct r as [[]|];try contradiction;exact Logic.I)) as [-> A].
 cbn [change_word unitUp] in A.
 split.
 - split;[exact (proper_end _ _ _ _ E C)|]. split;[|eexists;exact A].
   destruct D as [v V];exists v;unfold contains;rewrite (F _ _ E);exact V.
 - rewrite (on _ G),(numeric _ _ _ I).
   unfold fuel;rewrite (numeric _ _ _ A).
   destruct (N.eq_dec (w2n w) 0) as [Z|X].
   + assert (U:w=W 0) by (rewrite <- Z;apply eq_sym,id_n). subst w.
     rewrite (numeric _ _ _ (K (dec_clock s) _ C (conj D I) E)),Z;reflexivity.
   + destruct (number nz t=?0);[exact (next w X)|]. unfold remaining. destruct (w2n w=?0);lia.
Qed.
Theorem cost p a : keeps den p -> motion unitUp ix p=Some true -> closed p -> bound p a ->
 under starts (While test p) (2^64*(1+a)).
Proof.
 intros H M K A. apply (rank_under _ _ _ fuel);[| |intros s r t;apply carries;assumption|assumption].
 - intros s [_ [_ (w&W)]]. unfold fuel;rewrite (numeric _ _ _ W).
   unfold remaining;destruct (number nz s=?0),(w2n w=?0) eqn:B;try lia.
   apply N.eqb_neq in B;lia.
 - intros s L G. rewrite (on _ G);unfold remaining;destruct (number ix s=?0);lia.
Qed.
