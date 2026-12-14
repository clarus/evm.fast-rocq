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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit FrameFields CellVars Quartet LoopCases ZeroScan ReadRow Terminal PolyCode ReadZero ReadBLS .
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
Import ReadBLS.

From Galette.cakeml.semantics Require Import ast.
Lemma byte_shift s e x v a :proper s->WordData.gives s e a->
 eval s (panLang.Shift Lsl (LoadByte e) x)=Some v->mapped a.
Proof.
 intros P A H. cbn [eval] in H. destruct (eval s (LoadByte e)) eqn:L.
 - eapply byte_at;[exact P|exact A|exact L].
 - cbn [eval] in L. rewrite L in H;discriminate H.
Qed.
Lemma bent s x a v:proper s->has ZeroScan.src a s->has ZeroScan.ix (W 0) s->
 eval s (panLang.Shift Lsl ZeroScan.probe x)=Some v->mapped a.
Proof.
 intros P A I E. unfold ZeroScan.probe in E.
 pose proof (byte_shift _ _ _ _ _ P (WordData.add _ _ _ _ _ (var _ _ _ A) (var _ _ _ I)) E) as B.
 unfold W in B;rewrite (proj1 WORD_ADD_0) in B;exact B.
Qed.
Lemma first s e p q r t a :proper s->has ZeroScan.src a s->
 run (Seq (If e (Dec (strlit "w") One (panLang.Load One (ref ZeroScan.src)) p) Skip) q) s r t->
 Terminal.exits p=true->mapped a \/ run q s r t.
Proof.
 intros P A E H. destruct (Terminal.either _ _ (Dec (strlit "w") One (panLang.Load One (ref ZeroScan.src)) p) _ _ _ P H E) as [F|F];[left|auto].
 destruct (Unpack.scope _ _ _ _ _ _ _ F) as (v&u&X&_).
 destruct (word_read _ _ P _ X) as (b&B&C).
 pose proof (var _ _ _ A) as D. unfold WordData.gives in D;rewrite D in B;injection B as <-;exact C.
Qed.
Theorem parse s a r t:proper s->from s (strlit "u256_from_be") [V a;V (W 32)] r t->mapped a.
Proof.
 intros P (p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_u256_from_be in L.
 cbn [binding guestFn_u256_from_be] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as X I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 destruct (first u _ _ _ _ _ a P eq_refl E eq_refl) as [M|M] end;[exact M|].
 do 5 (destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok _ 0) M) as (?&G&_);clear M;rename G into M).
 destruct (ReadZero.head _ _ _ _ _ M) as (z&h&H).
 match type of H with run _ ?u _ _ =>assert (K:Contract.test u ZeroScan.cond true) by reflexivity end.
 destruct (LoopCases.enter _ _ _ _ _ K H) as (z1&u1&J&_).
 destruct (Unpack.scope _ _ _ _ _ _ _ J) as (v&u&_&_&F&_).
 destruct (Unpack.scope _ _ _ _ _ _ _ F) as (v2&t2&G&_).
 match type of G with eval ?u _=_=> exact (bent u _ a _ P eq_refl eq_refl G) end.
Qed.
Lemma bn254_parse_g1 :reader (strlit "bn254_parse_g1").
Proof.
 intros s a v y t P (p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_bn254_parse_g1 in L.
 cbn [binding guestFn_bn254_parse_g1] in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as X I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 destruct (Terminal.returned _ _ _ _ _ u _ _ P E) as (vs&v1&m&h&D&J&_) end.
 change (Some [V a;V (W 32)]=Some vs) in D. injection D as <-.
 match type of J with from ?u _ _ _ _ =>exact (parse u a _ _ P J) end.
Qed.
