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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances .
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck SiteScan CellVars ScalarArgs FrameFields BitCount Length256 CountBits SwapCode SwapLimit SwapMax LoopCases.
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
Implicit Types (id f:funname) (C:funname->list (exp 64)->bool).
Import SiteScan.
Import ScalarArgs.

Import WordData.
Import SwapCode SwapLimit SwapMax FrameFields.
Lemma body s i j r t : i<=256->j<=256->has val1 (W i) s->has val2 (W j) s->
 Completion.run line s r t->r=Some (panSem.Return (V (W (N.max i j)))) /\ image t=image s.
Proof.
 intros A B I J E. pose proof (WordData.lower s _ _ j i (var _ _ _ J) (var _ _ _ I) ltac:(lia) ltac:(lia)) as K.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)];
 pose proof (Unpack.choice _ _ _ _ _ _ _ K Y) as H;destruct (j<?i) eqn:D.
 - apply N.ltb_lt in D;rewrite N.max_l by lia.
   destruct (LoopCases.ret _ _ _ _ _ (var _ _ _ I) H) as [-> ->];split;reflexivity.
 - contradiction (W (proj1 (LoopCases.skip _ _ _ H))).
 - destruct (LoopCases.ret _ _ _ _ _ (var _ _ _ I) H) as [X _];discriminate X.
 - apply N.ltb_ge in D;rewrite N.max_r by lia. destruct (LoopCases.skip _ _ _ H) as [_ ->].
   destruct (LoopCases.ret _ _ _ _ _ (var _ _ _ J) F) as [-> ->];split;reflexivity.
Qed.
Lemma spec s i j r t : i<=256 -> j<=256 ->from s maximum [V (W i);V (W j)] r t->
 r=Some (panSem.Return (V (W (N.max i j)))) /\ image t=image s.
Proof.
 intros I J (p&loc&ret&A&E&_). unfold lookup_code in A;rewrite lookup in A.
 cbn [binding guestFn_max] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as U V0 H. subst p loc ret.
 match type of E with Completion.run _ ?u _ _ =>exact (body u i j _ _ I J eq_refl eq_refl E) end.
Qed.

Definition n1:=strlit "len1".
Definition n2:=strlit "len2".
Lemma read s t vs w1 w2 v:has n1 w1 s->has n2 w2 s->w2n w1<=256->w2n w2<=256->
 OPT_MMAP (eval s) [ref n1;ref n2]=Some vs->
 from s maximum vs (Some (panSem.Return v)) t->BitCount.small v 256.
Proof.
 intros A B C D F G. cbn [OPT_MMAP] in F. rewrite (var _ _ _ A),(var _ _ _ B) in F.
 injection F as <-. rewrite <- (id_n w1), <- (id_n w2) in G.
 pose proof (proj1 (spec _ _ _ _ _ C D G)) as H. injection H as H.
 exists (W (N.max (w2n w1) (w2n w2))). split;[exact H|].
 unfold W. rewrite w2n_n2w. change (dimword 64) with (2^64). rewrite N.mod_small;lia.
Qed.
