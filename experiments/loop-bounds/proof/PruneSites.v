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

Definition owner := routine guestFn__mpt_delete_node_body.
Definition descent := Allowances.at_fn guestFn__mpt_delete_node_body 0.
Definition pop := Allowances.pop.
Definition descend := match descent with While _ p=>p|_=>Skip end.
Definition ascend := match pop with While _ p=>p|_=>Skip end.
Definition go := strlit "go".
Definition res := strlit "res".
Definition parent := strlit "fnode".
Definition save f args := Call (Some (Some (Local,res),None)) f args : prog 64.
Definition invalidate := FrameCode.issue (strlit "node_invalidate") [ref node].
Definition zero i := SpineWrite.put node i (lit 0).
Definition extension := save (strlit "_delete_ext_finish")
 [ref parent;SpineWrite.cell top 24;SpineWrite.cell top 32;ref res].
Definition collapse key := save (strlit "_collapse_branch") [ref key].
Definition publish := Store (Op Add [ref parent;lit 32;Panop Mul [SpineWrite.cell top 32;lit 8]]) (ref res).
Definition update := If (Cmp Equal (SpineWrite.cell top 16) (lit 2))
 extension (Seq publish (collapse parent)).
Definition loops := Seq descent (Seq pop (panLang.Return (ref res))).
Lemma shape : owner=Dec top One (lit 0) (Dec res One (lit 0) (Dec go One (lit 1) loops)).
Proof. reflexivity. Qed.
Lemma first : descent=While (Octets.nz go) descend.
Proof. reflexivity. Qed.
Lemma last : pop=While SpineBound.condition ascend.
Proof. reflexivity. Qed.
Lemma up : ascend=Dec parent One (SpineWrite.cell top 8) (Seq update SpineFlow.follow).
Proof. reflexivity. Qed.
Definition sites := [(pop,capacity 40)].
Lemma covered : LexicalPlan.complete sites owner=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Record disjoint := {
 reset_cache:SpineStep.apart 40 invalidate;
 zero_one:SpineStep.apart 40 (zero 160);
 zero_two:SpineStep.apart 40 (zero 168);
 shrink:SpineStep.apart 40 (collapse node);
 replace:SpineStep.apart 40 publish;
 contract:SpineStep.apart 40 (collapse parent);
 fold_ext:SpineStep.apart 40 extension
}.
Ltac global_ok := eapply (Protected.proof _ _ DeleteFrame.intact);vm_compute;reflexivity.
Lemma pop_ok : disjoint->pops 40 ascend.
Proof.
 intros D. rewrite up. apply SpineFlow.local;[discriminate|].
 apply SpineFlow.prefix;[vm_compute;reflexivity|]. unfold update.
 apply SpineStep.choose.
 - apply protects_ok;[global_ok|apply fold_ext,D].
 - apply SpineStep.join;apply protects_ok;[global_ok|apply replace,D|global_ok|apply contract,D].
Qed.
Theorem cap : disjoint->limits 40 ascend (fun _ (n:N)=>n).
Proof.
 intros H. apply unwind;[rewrite up;unfold update,extension,publish,collapse,save,follow;plain|apply pop_ok,H].
Qed.
