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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax HeapFlow HeapTest Protected ScratchForty DeleteFrame BlockCode Carried Octets Falls DeletePaths DeletePrice.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode TableTrace Stationary Scratch Trap Lexical LexicalScan LexicalPlan Spine SpineAlloc SpineWrite SpineStep SpineFlow SpinePush SpineLoop SpineBound TrieCode TrieSilence.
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

Definition owner := routine guestFn__node_rlp_fill.
Definition guard := SpineBound.condition.
Definition step := match Allowances.encode with While _ p=>p|_=>Skip end.
Definition loop := While guard step.
Lemma certified : Allowances.encode=loop.
Proof. reflexivity. Qed.
Definition mark := strlit "mark".
Definition fr := strlit "fr".
Definition cf := strlit "cf".
Definition nd := strlit "nd".
Definition kind := strlit "k".
Definition child := strlit "child".
Definition found := strlit "found".
Definition index := strlit "i".
Definition begin key arg := FrameCode.issue (strlit "_node_rlp_begin") [ref key;ref arg].
Definition finish := FrameCode.issue (strlit "_node_rlp_finish") [ref top;ref nd].
Definition forward key arg q := Seq (put key 8 (ref arg))
  (Seq (put key 16 (lit 0)) (Seq (begin key arg) q)).
Definition push := frame cf 48 (forward cf child (SpinePush.install cf)).
Definition pop := Seq finish SpineFlow.follow.
Definition pick := If (FrameCode.nz (ref found)) push pop.
Definition search := match step with
 | Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq p _))))=>p
 | _=>Skip end.
Definition driver := Dec nd One (SpineWrite.cell top 8) (Dec kind One (SpineWrite.cell nd 0)
 (Dec child One (lit 0) (Dec found One (lit 0) (Seq search pick)))).
Definition tail := Seq (FrameCode.issue (strlit "scratch_release") [ref mark]) (panLang.Return (lit 0)).
Definition start := Dec top One (ref fr) (Seq loop tail).
Definition body := Seq (put fr 0 (lit 0)) (forward fr node start).
Definition make := DecCall fr One SpineAlloc.alloc [lit 48] body.
Lemma shape : step=driver.
Proof. reflexivity. Qed.
Lemma root : owner=DecCall mark One (strlit "scratch_mark") [] make.
Proof. reflexivity. Qed.
Definition sites := [(loop,2*capacity 48)].
Lemma covered : LexicalPlan.complete sites owner=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Definition functions := [
 strlit "alloc";
 strlit "nibble_list_to_compact";
 strlit "rlp_be_len";
 strlit "rlp_header_len";
 strlit "rlp_bytes_encoded_len";
 strlit "rlp_value_encoded_len";
 strlit "_node_rlp_begin";
 strlit "mpt_fail";
 strlit "node_ref_len";
 strlit "rlp_list_header_len";
 strlit "rlp_put_be";
 strlit "rlp_write_header";
 strlit "rlp_encode_list_header";
 strlit "memcpy";
 strlit "rlp_encode_bytes";
 strlit "memzero";
 strlit "keccak_f1600";
 strlit "keccak_absorb_block";
 strlit "keccak256";
 strlit "node_hash_cached";
 strlit "node_write_ref";
 strlit "_node_rlp_finish"].
Definition registry := Protected.extend Protected.start functions.
Theorem intact : Protected.valid arena registry.
Proof. apply Protected.checked;[apply Protected.initial|vm_cast_no_check (eq_refl true)]. Qed.
Record disjoint := {
 initial:SpineStep.apart 48 (begin fr node);
 more:SpineStep.apart 48 (begin cf child);
 done:SpineStep.apart 48 finish
}.
Lemma opening : disjoint->protects 48 (begin fr node).
Proof. intros D. apply protects_ok;[eapply (Protected.proof _ _ intact);vm_compute;reflexivity|apply initial,D]. Qed.
Lemma deeper : disjoint->protects 48 (begin cf child).
Proof. intros D. apply protects_ok;[eapply (Protected.proof _ _ intact);vm_compute;reflexivity|apply more,D]. Qed.
Lemma closing : disjoint->protects 48 finish.
Proof. intros D. apply protects_ok;[eapply (Protected.proof _ _ intact);vm_compute;reflexivity|apply done,D]. Qed.
