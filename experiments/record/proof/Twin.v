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
From Candidate.Round Require Import Mapped WordData Meter FiniteWalk Echo ReadOnly Mobile.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Stdlib Require Import List.
Import ListNotations panLang.
Definition radix := 2^64+1.
Definition encoded a s x i := i<radix /\
 ((i=0 /\ Frame.same x a s) \/ (exists w,has x w s /\ w2n w+1=i)).
Lemma code_cell xs a s x : update xs a s -> exists i,encoded a s x i.
Proof.
 intros M. destruct (M x) as [E|[_ [w W]]].
 - exists 0;split;[reflexivity|auto].
 - exists (w2n w+1);split;[pose proof (word_span w);unfold radix;lia|right;eauto].
Qed.
Lemma decode a s t x i : encoded a s x i ->encoded a t x i -> Frame.same x s t.
Proof.
 intros [_ [[U S]|[w [H J]]]] [_ [[V T]|[z [K L]]]];try lia.
 - exact (eq_trans T (eq_sym S)).
 - assert (E:w=z) by (apply word_eq_w2n;lia). subst z;exact (eq_trans K (eq_sym H)).
Qed.
Definition frame x y a s := proper s /\ inert a s /\ update [x;y] a s.
Definition mark x y a s i := exists j k, encoded a s x j /\ encoded a s y k /\ i=radix*j+k.
Lemma small x y a s i : mark x y a s i -> i<radix*radix.
Proof.
 intros [j [k [[J _] [[K _] ->]]]]. unfold radix in *;lia.
Qed.
Lemma reflected x y a s t i : frame x y a s ->frame x y a t ->
 mark x y a s i ->mark x y a t i -> erase s=erase t.
Proof.
 intros [_ [P S]] [_ [Q T]] [j [k [A [B U]]]] [n [m [C [D V]]]].
 assert (G:j=n /\ k=m) by (pose proof (proj1 B);pose proof (proj1 D);unfold radix in *;lia).
 destruct G as [-> ->].
 assert (L:locals t=locals s).
 { apply fmap_ext;intro z. destruct (decide (z=x)) as [->|F];[exact (decode _ _ _ _ _ A C)|].
   destruct (decide (z=y)) as [->|H];[exact (decode _ _ _ _ _ B D)|].
   destruct (S z) as [K|[[R|[R|R]] _]],(T z) as [W|[[E|[E|E]] _]];try contradiction;try congruence.
 }
 unfold inert in P,Q. pose proof (eq_trans P (eq_sym Q)) as E.
 pose proof (f_equal (set_locals (locals s)) E) as J.
 change (set_locals (locals s) (fixed s)=set_locals (locals s) (fixed t)) in J.
 rewrite <- L in J at 2.
 destruct s,t;exact J.
Qed.
Theorem cost x y e p b : clean p -> Mobile.moves [x;y] p -> Meter.finite p b ->
 Meter.finite (While e p) ((radix*radix+2)*(1+b)).
Proof.
 intros A B C. apply (Echo.priced e p b _ (frame x y) (mark x y)).
 - exact C.
 - intros s P;split;[exact P|split;[reflexivity|apply Mobile.id]].
 - intros a s t [P [H L]] [_ [r [E R]]].
   assert (T:update [x;y] a t) by exact (Mobile.join _ _ s _ L (B _ _ _ E R)).
   split.
   + split;[exact (proper_end _ _ _ _ E P)|split;[exact (ReadOnly.join a s t H (A (dec_clock s) _ _ P E))|exact T]].
   + destruct (code_cell _ _ _ x T) as [j J],(code_cell _ _ _ y T) as [k K].
     exists (radix*j+k),j,k;auto.
 - exact (small x y).
 - exact (reflected x y).
 - intros a s t i E H. change (mark x y a (erase s) i) in H. rewrite E in H. exact H.
Qed.
