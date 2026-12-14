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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow LastDigit DigitLength DigitStore DigitOut DigitMemory DivideCode DivideData ZeroProduct ZeroCalls MoreCode DigitCall .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr LocalKind DigitsArea DigitsScope DigitsWrite DigitsLoop DigitsDown DigitsCheck DigitsEmit LowerWrite DigitsTail .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
Import Completion WordData FrameFields.
Implicit Types (key other:varname) (e expr arg:exp 64) (i j k len:N) (f:funname).
Implicit Types (base:word 64) (size count digit:N).
Import DigitsArea.
Implicit Types (L:Context).
Import DigitsScope WordData.
Import DigitsWrite.
Import DigitsLoop.
Import DigitsDown.
Import DigitsCheck.
Implicit Types (value resultv:panSem.v 64).
Import DigitsEmit.
Import DigitsTail.

Definition name:=strlit "digits_divmod".
Theorem effect base s a k value resultv t:Buffer.area base 640->DigitMemory.anchor base s->proper s->
 k<=16->value<>ZeroProduct.zero->from s name [V a;V (W k);value] (Some (panSem.Return resultv)) t->
 patch base s t.
Proof.
 intros Y A C K D (p&l&ret0&L&E&T). unfold lookup_code,name in L;rewrite code_digits_divmod in L.
 cbn [binding guestFn_digits_divmod] in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as X I R;subst p l ret0.
 match type of E with run _ ?u _ _=>set (m0:=u) in * end.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _
   (WordData.add m0 (Var Global DigitMemory.ws) _ base _ A (lit_ok m0 216)) E) as (u1&E1&->).
 match type of E1 with run _ ?u _ _=>set (m1:=u) in * end.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _
   (WordData.add m1 (Var Global DigitMemory.ws) _ base _ A (lit_ok m1 352)) E1) as (u2&E2&->).
 match type of E2 with run _ ?u _ _=>set (m2:=u) in * end.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _
   (WordData.add m2 (Var Global DigitMemory.ws) _ base _ A (lit_ok m2 560)) E2) as (u3&E3&->).
 match type of E3 with run _ ?u _ _=>set (m3:=u) in * end.
 destruct (LowerWrite.after _ _ _ _ _ E3 eq_refl Logic.I) as (h&G&J).
 destruct (FrameCall.regular m3 _ _ _ C G) as (vs&u4&V0&(v&B)&->).
 change (Some [V (plus base 560);value]=Some vs) in V0;injection V0 as <-.
 destruct (written base 560 m3 _ _ _ Y ltac:(lia) A C B) as [P X].
 set (m4:=set_locals (locals m3) u4) in *.
 pose proof (outcome_ok _ m3 _ _ C G) as C4.
 destruct (Terminal.returned _ _ _ _ _ m4 _ _ C4 J) as (vs5&v5&u5&h5&F5&B5&_&J5&->).
 change (Some [V (plus base 560);V (W 8)]=Some vs5) in F5;injection F5 as <-.
 destruct (size_ok m4 _ _ _ (X D) B5) as (count&->&U).
 pose proof (DigitsScope.same DigitLength.name _ _ _ _ eq_refl C4 B5) as D5.
 match type of J5 with run _ ?u _ _=>set (m5:=u) in * end.
 destruct (Terminal.returned _ _ _ _ _ m5 _ _ (from_end _ _ _ _ _ C4 B5) J5) as (vs6&v6&u6&h6&F6&B6&_&J6&->).
 change (Some [V a;V (W k)]=Some vs6) in F6;injection F6 as <-.
 destruct (small _ _ _ _ _ K B6) as (size&->&H).
 pose proof (DigitsScope.same DigitLength.name _ _ _ _ eq_refl (from_end _ _ _ _ _ C4 B5) B6) as D6.
 match type of J6 with run _ ?u _ _=>set (m6:=u) in * end.
 change (image u4=image u5) in D5. change (image u5=image u6) in D6.
 unfold image in D5,D6;injection D5 as G5 Y5;injection D6 as G6 Y6.
 assert (P6:patch base s m6).
 { change (patch base s u6). unfold patch;rewrite <-G6,<-G5,<-Y6,<-Y5;exact P. }
 refine (DigitsArea.join _ s m6 h6 P6 _).
 refine (clean_tail _ _ _ U H m6 _ _ Y (from_end _ _ _ _ _ (from_end _ _ _ _ _ C4 B5) B6) _ J6 Logic.I).
 split;[unfold DigitMemory.anchor;rewrite (proj1 P6);exact A|].
 intros key fact [N|[N|[N|[N|N]]]];try contradiction;injection N as <- <-;reflexivity.
Qed.
