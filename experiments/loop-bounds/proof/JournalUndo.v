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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances HeapFlow Protected JournalStore MoreCode.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund NoReturn.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).
Import FrameCongruence.
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall.

Definition table := strlit "t".
Definition key := strlit "key".
Definition set_item := strlit "htab_set".
Definition del_item := strlit "htab_del".
Definition state_undo := strlit "state_restore".
Definition peek n := panLang.Load One (Op Add [ref JournalStore.rec;lit n]).
Definition update :=
 If (nz (peek 16)) (issue set_item [ref table;ref key;peek 24]) (issue del_item [ref table;ref key]).
Definition undo := JournalStore.pop
 (Dec JournalStore.rec One (JournalStore.address JournalStore.current)
  (Dec table One (panLang.Load One (ref JournalStore.rec)) (Dec key One (peek 8) update))).
Definition cond := Cmp Lower (ref (strlit "snap")) JournalStore.current.
Definition rollback := While cond undo.
Definition body := Seq rollback (panLang.Return (lit 0)).
Definition epi_code := Seq (If (nz (field ev 160)) (issue state_undo [field cc 24]) Skip)
 (panLang.Return (lit 0)).
Lemma real : routine guestFn_state_restore=body.
Proof. reflexivity. Qed.
Lemma real_epi : routine guestFn_frame_epilogue=epi_code.
Proof. reflexivity. Qed.
Lemma code : FLOOKUP installed epi=binding guestFn_frame_epilogue.
Proof. vm_cast_no_check (eq_refl (binding guestFn_frame_epilogue)). Qed.
Definition heads m m1 := forall (g:varname),g=ev \/ g=cc \/ g=empty ->
 FLOOKUP (FrameFields.reg m1) g=FLOOKUP (FrameFields.reg m) g.
Lemma safe : Protected.flow ev undo /\ Protected.flow cc undo /\ Protected.flow empty undo.
Proof.
 repeat split; apply (Protected.proof _ JournalStore.pool);
 first [apply Protected.checked;[apply Protected.initial|vm_cast_no_check (eq_refl true)]|
 vm_cast_no_check (eq_refl true)].
Qed.
Lemma no_change s t : proper s->run undo s None t->heads (image s) (image t).
Proof.
 intros P [E H] g [-> | [-> | ->]].
 - exact (proj1 safe _ _ _ P E Logic.I).
 - exact (proj1 (proj2 safe) _ _ _ P E Logic.I).
 - exact (proj2 (proj2 safe) _ _ _ P E Logic.I).
Qed.
Lemma lower s : enabled cond s->exists n,ptr (image s) JournalStore.count n /\ 0<w2n n.
Proof.
 intros G. destruct (ReachGuard.test false _ _ _ G) as (a&b&A&B&L).
 exists b;split;[exact B|]. change (w2n a<w2n b) in L;lia.
Qed.
