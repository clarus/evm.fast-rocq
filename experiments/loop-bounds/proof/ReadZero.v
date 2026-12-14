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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit FrameFields CellVars Quartet LoopCases ZeroScan ReadRow Terminal PolyCode .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Candidate Require Import Reduced.
Implicit Types (e:exp 64) (xs:list instance) (fuel:nat).
Import Lexical.
Import LexicalScan.
Import asm panLang.
Implicit Types (i j k n:N).
Import CountVisit.
Import Completion WordData.
Implicit Types (x y:exp 64) (d:N) (f:funname).
Import ReadRow.

Lemma head p q s r t :run (Seq p q) s r t->exists z u,run p s z u.
Proof. intros E. destruct (Unpack.separate _ _ _ _ _ E) as [[_ H]|(u&H&_)];eauto. Qed.
Lemma first_byte s r t a :proper s->has ZeroScan.src a s->has ZeroScan.ix (W 0) s->
 run ZeroScan.branch s r t->mapped a.
Proof.
 intros P A I H.
 assert (D:exists v,eval s ZeroScan.probe=Some v).
 { destruct H as [E R];unfold ZeroScan.branch in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s ZeroScan.probe) eqn:F;[eauto|]. cbn [eval] in E;rewrite F in E;reject E. }
 destruct D as [v H0]. unfold ZeroScan.probe in H0.
 pose proof (WordData.byte_at s _ _ _ P (WordData.add _ _ _ _ _ (var _ _ _ A) (var _ _ _ I)) H0) as L.
 unfold W in L;rewrite (proj1 WORD_ADD_0) in L;exact L.
Qed.
Lemma zero s r t a :proper s->has ZeroScan.src a s->has ZeroScan.lim (W 16) s->
 run (routine guestFn_is_zero_bytes) s r t->mapped a.
Proof.
 intros P A N0 E.
 change (run (Dec ZeroScan.ix One (lit 0) (Seq (While ZeroScan.cond ZeroScan.step) (panLang.Return (lit 1)))) s r t) in E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) E) as (u&F&->).
 set (m:=set_var ZeroScan.ix (V (W 0)) s) in *.
 destruct (head _ _ _ _ _ F) as (z&h&H).
 assert (B:has ZeroScan.src a m) by (apply FrameFields.other;[discriminate|exact A]).
 assert (C:has ZeroScan.lim (W 16) m) by (apply FrameFields.other;[discriminate|exact N0]).
 pose proof (WordData.lower m _ _ 0 16 (var _ _ _ (WordData.local _ _ _)) (var _ _ _ C) ltac:(lia) ltac:(lia)) as K.
 destruct (LoopCases.enter _ _ _ _ _ K H) as (z1&u1&J&_).
 destruct (head _ _ _ _ _ J) as (z2&u2&G).
 exact (first_byte (dec_clock m) z2 u2 a P B (WordData.local _ _ _) G).
Qed.
Theorem probe s a r t:proper s->from s (strlit "is_zero_bytes") [V a;V (W 16)] r t->mapped a.
Proof.
 intros P (p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_is_zero_bytes in L.
 cbn [binding guestFn_is_zero_bytes] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as X I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (zero u _ _ a P eq_refl eq_refl E) end.
Qed.
Local Transparent installed.
Lemma code_bls_fp_decode64 : FLOOKUP installed (strlit "bls_fp_decode64")=binding guestFn_bls_fp_decode64.
Proof. exact (eq_refl (binding guestFn_bls_fp_decode64) <: FLOOKUP installed (strlit "bls_fp_decode64")=binding guestFn_bls_fp_decode64). Qed.
Lemma code_g1_decode : FLOOKUP installed (strlit "g1_decode")=binding guestFn_g1_decode.
Proof. exact (eq_refl (binding guestFn_g1_decode) <: FLOOKUP installed (strlit "g1_decode")=binding guestFn_g1_decode). Qed.
Lemma code_g2_decode : FLOOKUP installed (strlit "g2_decode")=binding guestFn_g2_decode.
Proof. exact (eq_refl (binding guestFn_g2_decode) <: FLOOKUP installed (strlit "g2_decode")=binding guestFn_g2_decode). Qed.
Lemma code_u256_from_be : FLOOKUP installed (strlit "u256_from_be")=binding guestFn_u256_from_be.
Proof. exact (eq_refl (binding guestFn_u256_from_be) <: FLOOKUP installed (strlit "u256_from_be")=binding guestFn_u256_from_be). Qed.
Lemma code_bn254_parse_g1 : FLOOKUP installed (strlit "bn254_parse_g1")=binding guestFn_bn254_parse_g1.
Proof. exact (eq_refl (binding guestFn_bn254_parse_g1) <: FLOOKUP installed (strlit "bn254_parse_g1")=binding guestFn_bn254_parse_g1). Qed.
Local Opaque installed.
