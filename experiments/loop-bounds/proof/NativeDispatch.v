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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO HeaderReturn HeapRoom HeapFlow HeapTest Protected Carried BlockCode Subfields .
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode RootPrefix StartResult Epilogue NoEvmErr DigitsScope SafeCall RootRollback PrologueCode OnlyEvm RootFlow RootPrologue RootStart CoreWrites ChargeGas NativePath IdentityPre GradeRules.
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



From Candidate Require Import InputGuard.
Import FrameCode FrameStore FrameFields WordData.
Implicit Types (key:varname) (vs:list (v 64)) (id:funname).
Import ArenaOrder.


Import NewPointer.


Import OpenCode.

Import FrameCode FrameFields Completion FrameCall FrameCode.

Import FrameCode FrameStore FrameFields WordData FrameChain FrameCall.
Implicit Types (val:panSem.v 64) (flag:option (panSem.result 64)) (otherworld:World) (arg:exp 64).
Import RootRollback.
Import PrologueCode.
Import RootFlow.
Import RootPrologue.
Import ChargeGas.
Implicit Types (es:list (exp 64)) (out:Pair->World->Prop).
Import NativePath.

Definition invoke id:=Seq (issue id []) (panLang.Return (lit 0)).
Lemma fire Q n id s r t f:native Q n id->proper s->prepared Q n f (image s)->Trap.relevant r->
 Completion.run (invoke id) s r t->r<>None /\ post Q valid f r (image t).
Proof.
 intros M P H W E. destruct (Unpack.separate _ _ _ _ _ E) as [[B U]|(h&U&V0)].
 - split;[exact B|]. destruct (Unpack.direct (Some None) _ _ _ _ _ P U) as (u&z0&(vs&G&F)&R).
   destruct R as [(v&->&[D _])|(Y&<-&->)];[contradiction|].
   destruct r as [[| | | | |eid v| ]|];try contradiction.
   intros ->. exact (proj2 (M s vs u f P H) v F).
 - destruct (Unpack.leave _ _ _ _ V0) as (v&_&->&->).
   split;[discriminate|]. destruct (FrameCall.regular _ _ _ _ P U) as (vs&u&G&F&->).
   exact (proj1 (M s vs u f P H) F).
Qed.
Lemma branch Q n e id p:native Q n id->NativePath.path Q (prepared Q n) valid p->
 NativePath.path Q (prepared Q n) valid (Seq (If e (invoke id) Skip) p).
Proof.
 intros M A s f r t P H W E. destruct (Unpack.separate _ _ _ _ _ E) as [[B U]|(h&U&V0)].
 - destruct (FrameFields.fork _ _ _ _ _ _ U) as (w0&_&L).
   destruct (negb _);[exact (proj2 (fire _ _ _ _ _ _ _ M P H W L))|].
   contradiction (B (proj1 (LoopCases.skip _ _ _ L))).
 - destruct (FrameFields.fork _ _ _ _ _ _ U) as (w0&_&L).
   destruct (negb _);[contradiction (proj1 (fire _ _ _ _ None _ _ M P H Logic.I L) eq_refl)|].
   destruct (LoopCases.skip _ _ _ L) as [_ ->]. exact (A _ _ _ _ P H W V0).
Qed.
Lemma other Q n e p:NativePath.path Q (prepared Q n) valid (Seq (Raise (strlit "BlockErr") e) p).
Proof.
 intros s f r t P H W E. destruct (Unpack.separate _ _ _ _ _ E) as [[B U]|(h&U&V0)];
 destruct (GradeRules.raised _ _ _ _ _ U) as [v [D _]];[subst;discriminate W|discriminate D].
Qed.
Definition pending:=[strlit "pre_ecrecover";
 strlit "pre_sha256";
 strlit "pre_ripemd160";
 strlit "pre_alt_bn128_add";
 strlit "pre_alt_bn128_mul";
 strlit "pre_alt_bn128_pairing_check";
 strlit "pre_modexp";
 strlit "pre_blake2f";
 strlit "pre_kzg_point_evaluation";
 strlit "pre_bls_g1_add";
 strlit "pre_bls_g1_msm";
 strlit "pre_bls_g2_add";
 strlit "pre_bls_g2_msm";
 strlit "pre_bls_pairing";
 strlit "pre_bls_map_fp_to_g1";
 strlit "pre_bls_map_fp2_to_g2";
 strlit "pre_p256verify"].
Lemma code:FLOOKUP installed PrologueCode.start=Witness.binding guestFn_run_precompile.
Proof. vm_cast_no_check (eq_refl (Witness.binding guestFn_run_precompile)). Qed.
Theorem checked Q n:List.Forall (native Q n) pending->native Q n PrologueCode.start.
Proof.
 intros M. apply (NativePath.program _ _ _ _ code).
 cbn [routine guestFn_run_precompile panLang.body].
 unfold pending in M.
 do 3 (apply branch;[exact (List.Forall_inv M)|apply List.Forall_inv_tail in M]).
 apply branch;[apply IdentityPre.checked|].
 do 14 (apply branch;[exact (List.Forall_inv M)|apply List.Forall_inv_tail in M]).
 apply other.
Qed.
