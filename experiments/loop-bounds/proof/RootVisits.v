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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof.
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
Import FrameCode FrameFields FrameChain FrameStore FrameCall Completion.
Implicit Types (m:World) (f g:Pair) (fs:list Pair) (Q:World->list Pair->Prop) (K:World->Prop).
Implicit Types (n k i j:N) (x y:word 64).




Definition dispatch :=strlit "run_frames".
Definition caller :=routine guestFn_process_message.
Definition method :=routine guestFn_run_frames.
Definition price n :=[(FrameCode.loop,n)].
Definition initial Q n m :=exists f,chain m f [] /\ Q m [f] /\ weight m f<n.
Definition source Q n :=CallSites.checked dispatch (initial Q n) caller.
Lemma unique :CallSites.complete dispatch caller=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma complete n :CallProof.complete (price n) dispatch method=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma inside n :unused (price n) FrameCode.step=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma label n :Allowances.cap (price n) FrameCode.loop=Some n.
Proof. unfold price;cbn [Allowances.cap];destruct (programs _ _);[reflexivity|contradiction]. Qed.
Lemma loaded Q n :FrameContract.laws (with_guard Q)->CallProof.fact (price n) (initial Q n) method.
Proof.
 intros M s L (f&C&H&B).
 unfold method;rewrite actual_code. intros v E D.
 set (u:=set_var go v s).
 split;[|intros t _;exact Logic.I].
 intros U;split.
 - intros k K. change (Allowances.cap (price n) FrameCode.loop=Some k) in K.
   rewrite label in K;injection K as <-. intros fuel.
   assert (I:with_guard Q (image u) (weight (image s) f)).
   { exists f,[];split;[exact C|split;[exact H|cbn [total];rewrite N.add_0_r;reflexivity]]. }
   pose proof (FrameVisits.bound _ M fuel u _ (Seen.ok _ _ U) I). lia.
 - intros h _ _ _. exact (Lexical.quiet _ _ (inside n) _).
Qed.
Theorem limit Q n :FrameContract.laws (with_guard Q)->source Q n->times Allowances.frames n.
Proof.
 intros M U. rewrite FrameCode.certified.
 exact (CallTrace.attained _ _ _ _ _ _ (CallProof.run _ _ _ _ (complete n)
   (CallSites.run _ _ _ unique U) (loaded _ _ M)) (label n)).
Qed.
Definition singleton Q m :=exists f,chain m f [] /\ Q m [f].
