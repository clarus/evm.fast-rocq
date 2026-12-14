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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice HeaderReturn HeapRoom HeapAddress LastDigit.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence WorldFlow Borrow SafeWord Normally BorrowWrite BorrowPush BorrowStep.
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
Import FrameFields WordData.
Implicit Types (e:exp 64) (i j k:N).
Import FrameFields Completion Unpack WordData.
Implicit Types (key otherkey:varname) (stk l:list (word 64)) (fuel:nat).
Import Spine.
Import SpineAlloc.
Import SpineWrite.
Implicit Types (ks:list varname) (strict:bool).
Import SpineStep.
Import SpineFlow.
Import SpinePush.
Import SpineLoop.
Import SpineBound.
Import TrieSilence.
Import FrameFields Completion Unpack WordData Spine.
Implicit Types (g worldB:World) (f:funname) (R:WorldFlow.relation).
Import Borrow Spine SpineWrite.
Import Borrow Spine SpineWrite WordData.
Import BorrowWrite Borrow.
Import BorrowPush.
Import BorrowStep.

Definition invariant s t := known s ->known t /\ lower (image s) (image t).
Lemma block : SafeWord.through loop invariant.
Proof.
 apply SafeWord.repeated.
 - intros s r t E H. refine (Normally.fall step eq_refl s r t (conj E _) _);
   destruct r as [[]|];try contradiction;try exact Logic.I;split;discriminate.
 - intros s t C E I. exact (conj (leaves _ _ C E I) (down _ _ C I E)).
 - intros s I;split;[exact I|apply into,refl].
 - intros s t u F M A. destruct (F A) as [Y J],(M Y) as [K T].
   split;[exact K|exact (Borrow.compose _ _ _ J T)].
 - intros s t P A;exact (P A).
Qed.
Lemma finished s v t : proper s->known s->
 run (Seq loop (panLang.Return (lit 0))) s (Some (panSem.Return v)) t->lower (image s) (image t).
Proof.
 intros C I E. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&H&K)].
 - contradiction (W (Normally.fall loop eq_refl _ _ _ Y Logic.I)).
 - destruct (Unpack.leave _ _ _ _ K) as (z&_&_&->). exact (proj2 (block _ _ C H I)).
Qed.
Lemma body_ok s v t : proper s->run owner s (Some (panSem.Return v)) t ->lower (image s) (image t).
Proof.
 intros C E. cbn [owner routine guestFn__rlp_validate_items_body panLang.body] in E.
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as ([[a]| | ]&s1&_&Y&A&->);try discriminate Y.
 destruct (Unpack.scope _ _ _ _ _ _ _ A) as (w&s2&_&_&B&->).
 destruct (Unpack.scope _ _ _ _ _ _ _ B) as ([[b]| | ]&s3&_&Z&G&->);try discriminate Z.
 destruct (Unpack.scope _ _ _ _ _ _ _ G) as (u&s4&_&_&K&->).
 match type of K with run _ ?g _ _ =>refine (finished g _ _ C _ K) end.
 split;[exists a|exists b];repeat first [apply WordData.local|apply FrameFields.other;[discriminate|]].
Qed.
Definition name := strlit "_rlp_validate_items_body".
Theorem checked : WorldFlow.safe lower name.
Proof.
 intros args p l ret0 L s v t C E. unfold lookup_code,name in L;rewrite code__rlp_validate_items_body in L.
 cbn [binding guestFn__rlp_validate_items_body] in L.
 destruct (_ && _)%bool;[|discriminate L]. injection L as J X Y. subst p.
 exact (body_ok s _ _ C (conj E (Unpack.finished _))).
Qed.
