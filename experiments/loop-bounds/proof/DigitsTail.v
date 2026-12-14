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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr LocalKind DigitsArea DigitsScope DigitsWrite DigitsLoop DigitsDown DigitsCheck DigitsEmit LowerWrite .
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

Definition stage base size count:Context :=
 [(strlit "q",literal (plus base 216));(strlit "r",literal (plus base 352));
  (strlit "mm",literal (W size));(strlit "n",literal (W count))].
Definition divide := strlit "divmnu".
Definition args : list (exp 64):=[ref (strlit "q");ref (strlit "r");ref (strlit "u");
 ref (strlit "mm");ref (strlit "v");ref (strlit "n")].
Lemma child base size count :1<=count<=size->size<=16->
 clean base (stage base size count) (FrameCode.issue divide args).
Proof.
 intros M A s r t Y C I E R.
 destruct (Unpack.direct (Some None) divide args _ _ _ C E)
   as (u&z&(vs&H&F)&[(v&->&_&->)|(B&->&_)]).
 - pose proof (proj2 I _ _ (or_introl eq_refl)) as Q0.
   pose proof (proj2 I _ _ (or_intror (or_introl eq_refl))) as R0.
   pose proof (proj2 I _ _ (or_intror (or_intror (or_introl eq_refl)))) as M0.
   pose proof (proj2 I _ _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as N0.
   cbn [holds] in Q0,R0,M0,N0. unfold has in Q0,R0,M0,N0.
   cbn [args List.map OPT_MMAP eval ref] in H. rewrite Q0,R0,M0,N0 in H.
   destruct (FLOOKUP (locals s) (strlit "u")),(FLOOKUP (locals s) (strlit "v"));try discriminate H.
   injection H as <-. destruct F as (p&l&ret0&L&G&_). unfold lookup_code,divide in L;rewrite code_divmnu in L.
   cbn [binding guestFn_divmnu] in L. destruct (_ && _)%bool in L;[|discriminate L].
   injection L as X J Z;subst p l ret0.
   match type of G with run _ ?u _ _ =>
    refine (DigitsCheck.division base _ _ M A u _ _ Y C _ G Logic.I) end.
   split;[exact (proj1 I)|]. intros key fact [K|[K|[K|[K|K]]]];try contradiction;injection K as <- <-;reflexivity.
 - destruct z as [[]|];contradiction.
Qed.


Definition cmp :=Cmp Lower (ref (strlit "mm")) (ref (strlit "n")).
Definition early :=Call None (strlit "digits_to_u256") [ref (strlit "u")].
Lemma fork base size count q:count<=8->size<=16->
 (count<=size->clean base (stage base size count) q)->
 clean base (stage base size count) (Seq (If cmp early Skip) q).
Proof.
 intros M A X s r t Y C I E R.
 pose proof (proj2 I _ _ (or_intror (or_intror (or_introl eq_refl)))) as L.
 pose proof (proj2 I _ _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as H.
 pose proof (WordData.lower s (ref (strlit "mm")) (ref (strlit "n")) size count L H ltac:(lia) ltac:(lia)) as K.
 destruct (Unpack.separate _ _ _ _ _ E) as [[W F]|(u&F&J)].
 - exact (DigitsScope.neutral base (stage base size count) (If cmp early Skip) eq_refl _ _ _ Y C I F R).
 - pose proof (Unpack.choice cmp _ _ _ _ _ _ K F) as P.
   destruct (size<?count) eqn:B.
   + exfalso;exact (DigitCall.tail _ _ _ _ (proj1 P)).
   + apply N.ltb_ge in B;destruct (LoopCases.skip _ _ _ P) as [_ ->];exact (X B s _ _ Y C I J R).
Qed.
Definition tail:=match routine guestFn_digits_divmod with
 | Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ p)))))=>p
 | _=>Skip end.
Theorem clean_tail base size count:1<=count<=8->size<=16->clean base (stage base size count) tail.
Proof.
 intros M A. cbn [tail routine guestFn_digits_divmod panLang.body].
 apply DigitsScope.ignore;[boolean|].
 apply DigitsArea.seq;[boolean|sweep|].
 apply fork;[lia|exact A|intros B].
 do 2 (apply DigitsArea.seq;[boolean|sweep|]).
 apply DigitsArea.seq;[boolean|apply child;lia|sweep].
Qed.
