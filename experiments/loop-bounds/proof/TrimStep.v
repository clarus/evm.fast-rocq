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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode Stationary TableGuard TableWrites TableTrace TableDebit DeleteEffect.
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
Import Stationary.
Implicit Types (key otherkey:varname) (ks:list varname).
Import TableGuard.
Import TableWrites.
Import TableTrace.
Import TableDebit.
Import DeleteEffect.

Definition remove (arg:exp 64) :=
 Call (Some (None,None)) (strlit "htab_del") [ref table;arg] : prog 64.
Definition trims p := forall s a t,live p s ->has table a s->run p s None t->
 locals t=locals s /\ effect s a t.
Lemma call arg : TableGuard.separate ->trims (remove arg).
Proof.
 intros M s a t L A [E H]. pose proof (ok _ _ L) as C.
 unfold remove in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:K;[|discriminate E].
 destruct (lookup_code _ _ _) as [[p [loc ret0]]|] eqn:B;[|discriminate E].
 destruct (clock s=?0) eqn:Z;[discriminate E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s loc) in E. destruct (evaluate (p,Meter.entry s loc)) as [[[| | | |v| | ]|] u] eqn:G;try discriminate E.
 destruct (negb _);[discriminate E|]. injection E as <-. split;[reflexivity|].
 pose proof (Successor.next _ _ _ _ L (Seen.invoke _ _ _ _ _ _ _ _ K B Z)) as T.
 cbn [OPT_MMAP eval ref] in K. unfold has in A. rewrite A in K. destruct (eval s arg) as [v0|];[|discriminate K].
 injection K as <-. rewrite (proj1 C) in B.
 unfold lookup_code in B. rewrite code_htab_del in B. cbn [binding guestFn_htab_del] in B.
 destruct (_ && _)%bool;[|discriminate B].
 injection B as W U V. subst p loc ret0.
 match type of G with evaluate (_,?st)=_ =>
   refine (htab M st a v u T _ (conj G (Unpack.finished _))) end.
 split;[reflexivity|intros y Y;contradiction].
Qed.
Lemma local key e p : table<>key ->trims p ->trims (Dec key One e p).
Proof.
 intros D M s a t L A E. destruct (dec_run _ _ _ _ _ _ _ L E) as (v&u&V&Y&J&K&->).
 destruct (M _ _ _ J (FrameFields.other _ _ _ _ _ D A) K) as [X F].
 split;[exact (Stationary.closed _ _ _ _ X)|exact F].
Qed.
Definition guard := Cmp Lower (ref (strlit "n")) (panLang.Load One (offset table 24)) : exp 64.
Definition step := match Allowances.truncate with While _ p=>p|_=>Skip end.
Lemma certified : Allowances.truncate=While guard step.
Proof. reflexivity. Qed.
Lemma run_step : TableGuard.separate->trims step.
Proof.
 intros M. apply local;[discriminate|]. apply local;[discriminate|]. apply call,M.
Qed.
