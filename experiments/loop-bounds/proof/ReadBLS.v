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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit FrameFields CellVars Quartet LoopCases ZeroScan ReadRow Terminal PolyCode ReadZero .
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
Import ReadZero.

Definition reader f :=forall s a (v y:panSem.v 64) t,proper s->
 from s f [V a;v] (Some (panSem.Return y)) t ->mapped a.
Lemma bls_fp_decode64 :reader (strlit "bls_fp_decode64").
Proof.
 intros s a v y t P (p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_bls_fp_decode64 in L.
 cbn [binding guestFn_bls_fp_decode64] in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as X I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 destruct (Terminal.returned _ _ _ _ _ u _ _ P E) as (vs&v1&m&h&D&J&_) end.
 change (Some [V a;V (W 16)]=Some vs) in D. injection D as <-.
 match type of J with from ?u _ _ _ _ =>exact (probe u a _ _ P J) end.
Qed.
Lemma g1_decode :reader (strlit "g1_decode").
Proof.
 intros s a v y t P (p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_g1_decode in L.
 cbn [binding guestFn_g1_decode] in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as X I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 destruct (Terminal.returned _ _ _ _ _ u _ _ P E) as (vs&v1&m&h&D&J&_) end.
 change (Some [V a;v]=Some vs) in D. injection D as <-.
 match type of J with from ?u _ _ _ _ =>exact (bls_fp_decode64 u a v _ _ P J) end.
Qed.
Lemma g2_decode :reader (strlit "g2_decode").
Proof.
 intros s a v y t P (p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_g2_decode in L.
 cbn [binding guestFn_g2_decode] in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as X I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 destruct (Terminal.returned _ _ _ _ _ u _ _ P E) as (vs&v1&m&h&D&J&_) end.
 change (Some [V a;v]=Some vs) in D. injection D as <-.
 match type of J with from ?u _ _ _ _ =>exact (bls_fp_decode64 u a v _ _ P J) end.
Qed.
Lemma uses key key2 x e f p : reader f->
 touch (Dec key One x (DecCall key2 One f [ref key;e] p)) x.
Proof.
 intros M s C r t E H. destruct (Unpack.scope _ _ _ _ _ _ _ (ongoing _ _ _ _ E H))
  as (v&u&X&A&F&_). destruct v as [[w]| |];try discriminate A.
 exists w;split;[exact X|].
 set (m:=set_var key (V w) s).
 destruct (binding_run _ _ _ _ _ m _ _ C F)
   as (u1&z&(vs&Y&J)&[(y&h&->&_)|(S&->&_)]).
 - pose proof (CellVars.field m key (V w) (WordData.local s key w)) as K.
   cbn [OPT_MMAP] in Y. rewrite K in Y. destruct (eval m e) as [v|];[|discriminate Y].
   injection Y as <-. exact (M m w v _ _ C J).
 - destruct z as [[]|];contradiction.
Qed.
