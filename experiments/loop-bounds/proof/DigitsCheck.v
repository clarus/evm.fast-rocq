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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow LastDigit DigitLength DigitStore DigitOut DigitMemory DivideCode DivideData .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr LocalKind DigitsArea DigitsScope DigitsWrite DigitsLoop DigitsDown .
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

Lemma const base L k :gives_word base L (lit k) (W k).
Proof. intros s _;reflexivity. Qed.

Ltac assigned_fact :=
 first [left;reflexivity|right;assigned_fact].
Ltac get_value :=
 lazymatch goal with
 | |- gives_word _ _ (Var Local _) _ =>apply named;assigned_fact
 | |- gives_word _ _ (panLang.Const _) _ =>apply const
 | |- gives_word _ _ (Op Add [_;Panop Mul _]) _ =>eapply address;get_value
 | |- gives_word _ _ (Op Add _) _ =>eapply plus_n;get_value
 | |- gives_word _ _ (Op Sub _) _ =>eapply minus;[idtac|idtac|get_value|get_value];lia
 end.
Ltac single_value :=
 first [apply DigitsWrite.op|apply shift|apply known;assigned_fact|apply limb;assigned_fact|apply constant].
Ltac boolean := vm_compute;reflexivity.
Ltac sweep :=
 lazymatch goal with
 | |- clean _ _ (Seq (Assign Local ?key _) (Seq (While (Cmp Lower (panLang.Const _) (Var Local ?key)) _) _)) =>
    eapply DigitsDown.start;[boolean|boolean|boolean|idtac|get_value|intros ? ?;sweep|sweep];lia
 | |- clean _ (tag ?key _ _) (Seq (Assign Local ?key (Op Sub _)) _) =>
    apply DigitsDown.advance;[boolean|lia|sweep]
 | |- clean _ _ (Seq _ _)=>apply DigitsArea.seq;[boolean|sweep|sweep]
 | |- clean _ _ (Store _ _)=>eapply DigitsWrite.write;[idtac|get_value|single_value];lia
 | |- clean _ _ (While (Cmp Lower (Var Local _) _) _) =>
    eapply DigitsLoop.up;[boolean|idtac|get_value|intros ? ?;sweep];lia
 | |- clean _ _ (If _ _ _)=>apply DigitsScope.choose;sweep
 | |- clean _ _ (Dec _ One (Op Add [Var Global _;panLang.Const _]) _)=>
    eapply base_ptr;[boolean|sweep]
 | |- clean _ _ (Dec (strlit "k") _ _ _)=>apply DigitsScope.scope;[boolean|sweep]
 | |- clean _ _ (Dec (strlit "qhat") _ _ _)=>apply DigitsScope.scope;[boolean|sweep]
 | |- clean _ _ (Dec (strlit "tt") _ _ _)=>apply DigitsScope.scope;[boolean|sweep]
 | |- clean _ _ (Dec _ _ _ _)=>apply DigitsScope.ignore;[boolean|sweep]
 | |- clean _ _ (DecCall _ _ _ _ _)=>apply DigitsScope.bind;[boolean|boolean|sweep]
 | |- clean _ _ _=>apply DigitsScope.neutral;boolean
 end.
Definition inputs base size count:Context :=
 [(strlit "q",literal (plus base 216));(strlit "r",literal (plus base 352));
  (strlit "m",literal (W size));(strlit "n",literal (W count))].
Lemma division base size count:1<=count<=size->size<=16->
 clean base (inputs base size count) (routine guestFn_divmnu).
Proof.
 intros M A. cbn [routine guestFn_divmnu panLang.body].
 sweep.
Qed.
