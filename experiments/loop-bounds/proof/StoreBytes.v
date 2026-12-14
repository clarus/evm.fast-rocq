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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple HeapRoom ScratchArena .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal CopySlice CopyAvailable NoEvmErr Trap Scratch HeapExact WorldFlow DigitsScope Grade SafeCall CellVars CellCall .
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

Import asm panLang WordData FrameFields FrameCall PaintCode PaintLoop.
Implicit Types (base:word 64) (width len i j k n:N).
Import CopySlice.
Import CopySlice FrameFields WordData.
Implicit Types (f:funname) (key:varname) (e:exp 64).
Import SafeCall.
Import WordData PaintWord.
Implicit Types (expr:exp 64).

Lemma code_st_be32 : FLOOKUP installed (strlit "st_be32")=binding guestFn_st_be32.
Proof. exact (eq_refl (binding guestFn_st_be32) <: FLOOKUP installed (strlit "st_be32")=binding guestFn_st_be32). Qed.
Lemma code_st_be64 : FLOOKUP installed (strlit "st_be64")=binding guestFn_st_be64.
Proof. exact (eq_refl (binding guestFn_st_be64) <: FLOOKUP installed (strlit "st_be64")=binding guestFn_st_be64). Qed.
Lemma code_bswap64 : FLOOKUP installed (strlit "bswap64")=binding guestFn_bswap64.
Proof. exact (eq_refl (binding guestFn_bswap64) <: FLOOKUP installed (strlit "bswap64")=binding guestFn_bswap64). Qed.
Lemma code_u256_to_be32 : FLOOKUP installed (strlit "u256_to_be32")=binding guestFn_u256_to_be32.
Proof. exact (eq_refl (binding guestFn_u256_to_be32) <: FLOOKUP installed (strlit "u256_to_be32")=binding guestFn_u256_to_be32). Qed.
Lemma code_to_address_masked : FLOOKUP installed (strlit "to_address_masked")=binding guestFn_to_address_masked.
Proof. exact (eq_refl (binding guestFn_to_address_masked) <: FLOOKUP installed (strlit "to_address_masked")=binding guestFn_to_address_masked). Qed.
Definition addr:=strlit "p".
Definition temp:=strlit "w".
Definition swap:=strlit "bswap64".
Definition be32:=strlit "st_be32".
Definition be64:=strlit "st_be64".
Definition emit:=strlit "u256_to_be32".
Definition run_writer f len:=forall base width a s v val t,proper s->part base width a len->
 from s f [V a;val] (Some (panSem.Return v)) t->delta base width s t.
Definition clean key len p:=forall base width a s v t,proper s->part base width a len->has key a s->
 run p s (Some (panSem.Return v)) t->delta base width s t.
Definition pointing key i e:=forall a s,has key a s->gives s e (plus a i).
Lemma at0 key:pointing key 0 (ref key).
Proof. intros a s H;unfold plus,W;rewrite (proj1 WORD_ADD_0);exact H. Qed.
Lemma at_i key i:pointing key i (Op Add [ref key;lit i]).
Proof. intros a s H;exact (WordData.add _ _ _ _ _ (var _ _ _ H) (lit_ok s i)). Qed.
Lemma shifted base width a len i k :part base width a len->i+k<=len->part base width (plus a i) k.
Proof.
 intros [M [A B]] L. split;[exact M|]. destruct M as [K _]. rewrite Cyclic.small_add by lia;lia.
Qed.
Lemma byte key len i e expr p:pointing key i e->i<len->clean key len p->
 clean key len (Seq (StoreByte e expr) p).
Proof.
 intros A B M base width a s v t C D H E.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (u&G&J).
 destruct (PaintWord.byte _ _ _ _ _ _ _ _ (proj1 D) (subrange _ _ _ _ _ D B) (A _ _ H) G) as [_ [X K]].
 exact (PaintCode.join _ _ _ _ _ X (M _ _ _ _ _ _ (outcome_ok _ _ _ _ C G) D (CellVars.read_set _ _ _ _ H K) J)).
Qed.
Lemma commit key len e:clean key len (panLang.Return e).
Proof. intros base width a s v t C D H E;destruct (Unpack.leave _ _ _ _ E) as (_&_&_&->);exact (PaintCode.nil base width s). Qed.
Lemma call key len i f k e expr p:pointing key i e->run_writer f k->i+k<=len->clean key len p->
 clean key len (Seq (FrameCode.issue f [e;expr]) p).
Proof.
 intros A B L M base width a s v t C D H E.
 destruct (LowerWrite.after _ _ _ _ _ E eq_refl Logic.I) as (h&G&J).
 destruct (FrameCall.regular _ _ _ _ C G) as (vs&u&R&(x&F)&->).
 pose proof (A _ _ H) as X. cbn [OPT_MMAP] in R;unfold gives in X;rewrite X in R.
 destruct (eval s expr) as [z|];[|discriminate R];injection R as <-.
 exact (PaintCode.join _ _ s (set_locals (locals s) u) t
   (B _ _ _ s _ _ _ C (shifted _ _ _ _ _ _ D L) F)
   (M _ _ _ _ _ _ (outcome_ok _ _ _ _ C G) D H J)).
Qed.
Lemma short:run_writer be32 4.
Proof.
 intros base width a s v val t C D (p&l&ret0&A&F&_). unfold lookup_code,be32 in A;rewrite code_st_be32 in A.
 cbn [binding guestFn_st_be32] in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as V1 U Z;subst p l ret0.
 assert (M:clean addr 4 (routine guestFn_st_be32)).
 { cbn [routine guestFn_st_be32 panLang.body].
   eapply byte;[apply at0|lia|]. do 3 (eapply byte;[apply at_i|lia|]). apply commit. }
 match type of F with run _ ?g _ _=>exact (M _ _ _ g _ _ C D eq_refl F) end.
Qed.
