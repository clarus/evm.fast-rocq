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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode Stationary TableGuard TableWrites.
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

Definition stays p := forall s r t,run p s r t ->r=None /\ locals t=locals s.
Fixpoint quiet p := match p with
 | Skip|Store _ _=>true
 | Seq l q|If _ l q=>(quiet l&&quiet q)%bool
 | Dec _ _ _ q=>quiet q
 | _=>false end.
Lemma preserves p : quiet p=true->stays p.
Proof.
 revert p. fix IH 1. intros p A s r t E.
 destruct p as [|key sh e q| | | | | |l q|e l q| | | | | | | | | | | |];
 cbn [quiet] in A;try discriminate A;try apply Bool.andb_true_iff in A as [L R].
 - destruct (LoopCases.skip _ _ _ E) as [-> ->]. auto.
 - destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&_&_&H&->).
   destruct (IH _ A _ _ _ H) as [-> K]. split;[reflexivity|exact (closed _ _ _ _ K)].
 - destruct E as [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s _) as [[[w]| | ]|];try solve [reject E].
   destruct (eval s _);[|reject E]. destruct (mem_stores _ _ _ _);[|reject E].
   injection E as <- <-. split;reflexivity.
 - destruct (Unpack.separate _ _ _ _ _ E) as [[W M]|(u&H&K)].
   + contradiction (W (proj1 (IH _ L _ _ _ M))).
   + destruct (IH _ R _ _ _ K) as [-> U]. split;[reflexivity|rewrite U;exact (proj2 (IH _ L _ _ _ H))].
 - destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&H).
   destruct (negb _);[exact (IH _ L _ _ _ H)|exact (IH _ R _ _ _ H)].
Qed.
Lemma after s r t p q : live (Seq p q) s->run (Seq p q) s r t->
 (r<>None /\ run p s r t) \/ exists u,run p s None u /\ live q u /\ run q u r t.
Proof.
 intros L E. destruct (Unpack.separate _ _ _ _ _ E) as [H|(u&H&K)];[left;exact H|].
 right. exists u;split;[exact H|split;[exact (Successor.next _ _ _ _ L (Seen.rhs _ _ _ _ (proj1 H)))|exact K]].
Qed.
Lemma dec_run key sh e q s r t : live (Dec key sh e q) s ->run (Dec key sh e q) s r t ->
 exists v u,eval s e=Some v /\ shape_of v=sh /\ live q (set_var key v s) /\
 run q (set_var key v s) r u /\ t=restore key s u.
Proof.
 intros L E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v&u&V&Y&H&->).
 exists v,u. split;[exact V|split;[exact Y|split;[|auto]]].
 exact (Successor.next _ _ _ _ L (Seen.scope _ _ _ _ _ _ V (eq_sym Y))).
Qed.
Lemma returning key sh f xs q s v0 t : live (DecCall key sh f xs q) s ->
 run (DecCall key sh f xs q) s (Some (panSem.Return v0)) t ->
 exists v u h,actual s f xs (Some (panSem.Return v)) u /\ shape_of v=sh /\
 live q (Meter.later s key v u) /\ run q (Meter.later s key v u) (Some (panSem.Return v0)) h /\
 t=restore key s h.
Proof.
 intros L [E H]. pose proof (ok _ _ L) as C.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:K;[|discriminate E].
 destruct (lookup_code _ _ _) as [[p [loc ret0]]|] eqn:M;[|discriminate E].
 destruct (clock s=?0) eqn:B;[discriminate E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s loc) in E. destruct (evaluate (p,Meter.entry s loc)) as [[[| | | |v| | ]|] u] eqn:G;try discriminate E.
 destruct (_ && _)%bool eqn:J;[|discriminate E].
 fold (Meter.later s key v u) in E.
 destruct (evaluate (q,_)) as [z h] eqn:Y. injection E as R T;subst z t.
 exists v,u,h. split.
 - exists args;split;[exact K|]. exists p,loc,ret0. rewrite <- (proj1 C).
   split;[exact M|split;[split;[exact G|apply Unpack.finished]|exact Logic.I]].
 - split;[apply Bool.andb_true_iff in J as [J _];apply bool_decide_spec in J;exact J|].
   split;[exact (Successor.next _ _ _ _ L (Seen.resume _ _ _ _ _ _ _ _ _ _ _ _ K M B G J))|].
   split;[split;assumption|reflexivity].
Qed.
