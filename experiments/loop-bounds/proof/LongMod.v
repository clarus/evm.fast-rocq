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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr LocalKind DigitsArea DigitsScope DigitsWrite DigitsLoop DigitsDown DigitsCheck DigitsEmit LowerWrite DigitsTail DigitsRun BorrowWrite SpineWrite LongOp LongCall .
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
Import DigitsRun.
Import LongOp.
Import LongCall.

Definition bounded f :=forall base s vs v t,Buffer.area base 640->proper s->
 DigitMemory.anchor base s->from s f vs (Some (panSem.Return v)) t->patch base s t.
Lemma verify f (decl0:decl 64) :FLOOKUP installed f=binding decl0->
 (forall base,protected base (routine decl0))->bounded f.
Proof.
 intros D M base s vs v t Y C I (p&l&ret0&A&E&_).
 unfold lookup_code in A;rewrite D in A;destruct decl0 as [| | |];cbn [binding] in A;try discriminate A.
 destruct (_ && _)%bool in A;[|discriminate A]. injection A as X R T;subst p.
 exact (M _ (Meter.entry s l) _ _ Y C I E).
Qed.
Definition divmod:=strlit "u256_divmod".
Definition modulo:=strlit "u256_mod".
Lemma divmod_ok:bounded divmod.
Proof.
 apply (verify _ _ code_u256_divmod);intro base. cbn [routine guestFn_u256_divmod panLang.body].
 apply (LongOp.test _ (strlit "b")).
 apply LongOp.bind;[discriminate|boolean|boolean|].
 do 2 (apply LongOp.either;[unfold LongOp.exits;apply Terminal.no;boolean|apply LongOp.silent;boolean|]).
 apply LongOp.workspace;[discriminate|boolean|].
 eapply LongCall.emit;[get_value|lia|]. apply LongCall.done;[get_value|lia|boolean].
Qed.
Lemma code_u256_mod : FLOOKUP installed (strlit "u256_mod")=binding guestFn_u256_mod.
Proof. exact (eq_refl (binding guestFn_u256_mod) <: FLOOKUP installed (strlit "u256_mod")=binding guestFn_u256_mod). Qed.
Lemma code_u256_addmod : FLOOKUP installed (strlit "u256_addmod")=binding guestFn_u256_addmod.
Proof. exact (eq_refl (binding guestFn_u256_addmod) <: FLOOKUP installed (strlit "u256_addmod")=binding guestFn_u256_addmod). Qed.
Lemma code_u256_mulmod : FLOOKUP installed (strlit "u256_mulmod")=binding guestFn_u256_mulmod.
Proof. exact (eq_refl (binding guestFn_u256_mulmod) <: FLOOKUP installed (strlit "u256_mulmod")=binding guestFn_u256_mulmod). Qed.
Lemma mod_ok:bounded modulo.
Proof.
 apply (verify _ _ code_u256_mod);intros base s v t Y C I E.
 cbn [routine guestFn_u256_mod panLang.body] in E.
 destruct (Terminal.returned _ _ _ _ _ _ _ _ C E) as (vs&z&u&h&R&F&_&J&->).
 pose proof (divmod_ok _ _ _ _ _ Y C I F) as K. destruct (Unpack.leave _ _ _ _ J) as (x&_&_&->). exact K.
Qed.
Lemma small base key L xs:safe base key L (Call None modulo xs).
Proof.
 intros s v t Y C I N E. destruct (Unpack.direct None _ _ _ _ _ C E)
   as (u&z&(vs&R&F)&[(w&->&K)|(X&H&_)]).
 - destruct K as [_ ->];exact (mod_ok _ _ _ _ _ Y C (proj1 I) F).
 - subst z;contradiction.
Qed.

Lemma addmod_ok:bounded (strlit "u256_addmod").
Proof.
 apply (verify _ _ code_u256_addmod);intro base. cbn [routine guestFn_u256_addmod panLang.body].
 apply (LongOp.test _ (strlit "m")).
 apply LongOp.bind;[discriminate|boolean|boolean|]. apply LongOp.ignore;[discriminate|boolean|].
 apply LongOp.either;[apply call_exit|apply small|].
 apply LongOp.workspace;[discriminate|boolean|].
 eapply LongCall.emit;[get_value|lia|].
 do 2 (eapply LongCall.store;[apply named;assigned_fact|lia|]).
 apply LongCall.final;[get_value|lia].
Qed.
Lemma mulmod_ok:bounded (strlit "u256_mulmod").
Proof.
 apply (verify _ _ code_u256_mulmod);intro base. cbn [routine guestFn_u256_mulmod panLang.body].
 apply (LongOp.test _ (strlit "m")). apply LongOp.workspace;[discriminate|boolean|].
 apply LongOp.either.
 - apply scope_exit,seq_exit,seq_exit,call_exit.
 - apply LongOp.bind;[discriminate|boolean|boolean|].
   apply LongOp.either;[apply call_exit|apply small|].
   eapply LongCall.emit;[get_value|lia|]. apply LongCall.final;[get_value|lia].
 - apply LongOp.bind;[discriminate|boolean|boolean|].
   eapply LongCall.emit;[get_value|lia|]. eapply LongCall.emit;[eapply plus_offset;get_value|lia|].
   apply LongCall.final;[get_value|lia].
Qed.
