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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode OpenFields FrameOpen NoContinue Classify FrameStep FrameException FrameRefund Rollback RootDone JournalUndo RootClose StartCode RootPrefix StartResult Epilogue NoEvmErr DigitsScope SafeCall RootRollback GradeRules PrologueCode.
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
Import NoEvmErr.
From Candidate Require Import FeeTable.
Lemma handled name es dst id key p :NoEvmErr.safe name->NoEvmErr.sound p->
 NoEvmErr.sound (Call (Some (dst,Some (id,(key,p)))) name es).
Proof.
 intros M A s v t P [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:K;[|discriminate E].
 rewrite (proj1 P) in E. destruct (lookup_code _ _ _) as [[q [loc ret0]]|] eqn:B;[|discriminate E].
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 fold (Meter.entry s loc) in E. destruct (evaluate (q,Meter.entry s loc)) as [z0 u] eqn:G.
 destruct z0 as [[| | | |w0|eid w0| ]|];try discriminate E.
 - destruct (negb _);[discriminate E|]. destruct dst as [[kind x0]|];try discriminate E.
   destruct (is_valid_value _ _ _ _);discriminate E.
 - destruct (bool_decide _) eqn:T.
   + destruct (FLOOKUP _ _);[|discriminate E]. destruct (_ && _)%bool;[|discriminate E].
     exact (A (Meter.later s key w0 u) _ _ (proper_end _ _ _ _ G P) (conj E H)).
   + injection E as U V0 J. subst eid v. eapply (M s args w0 u P). exists q,loc,ret0.
     split;[exact B|split;[split;[exact G|split;discriminate]|exact Logic.I]].
Qed.
Fixpoint scan D p :=
 match p with
 | Dec _ _ _ q | While _ q => scan D q
 | DecCall _ _ name _ q => D name && scan D q
 | Call (Some (_,None)) name _|Call None name _=>D name
 | Call (Some (_,Some (_,(_,q)))) name _=>D name && scan D q
 | Raise id _=>negb (bool_decide (id=exception))
 | If _ p q|Seq p q=>scan D p && scan D q
 | _=>silent p end.

Lemma call name es dst :safe name->sound (syntax dst name es).
Proof.
 intros A s v t P E.
 destruct (Unpack.direct dst _ _ _ _ _ P E) as (u&z0&(vs&F&D)&T).
 destruct T as [(w&->&K)|(_&<-&_)].
 - destruct dst as [[[[] j]|]|];cbn [called_post] in K;destruct K as [K _];discriminate K.
 - exact (A _ _ _ _ P D).
Qed.
Theorem proof D :valid D->forall p,scan D p=true->sound p.
Proof.
 intros M. fix IH 1.
 intros p A;destruct p as [|x sh e q|k y e| | | | |l q|e l q|e q| | |k name es|x sh name es q| | | | | | |];
 try solve [apply atom;exact A];cbn [scan] in A;try apply Bool.andb_true_iff in A as [L B].
 - intros s v t P E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (w&u&_&_&G&_).
   exact (IH _ A (set_var x w s) _ _ P G).
 - intros s v t P E. destruct (Unpack.separate _ _ _ _ _ E) as [[_ H]|(u&H&G)].
   + exact (IH _ L _ _ _ P H).
   + exact (IH _ B _ _ _ (outcome_ok _ _ _ _ P H) G).
 - intros s v t P E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&U).
   destruct (negb _);[exact (IH _ L _ _ _ P U)|exact (IH _ B _ _ _ P U)].
 - exact (many _ _ (IH _ A)).
 - destruct k as [[dst [[id [key h]]|]]|];[|exact (call _ _ (Some dst) (M _ A))|exact (call _ _ None (M _ A))].
   apply Bool.andb_true_iff in A as [L B]. exact (handled _ _ _ _ _ _ (M _ L) (IH h B)).
 - intros s v t P E. destruct (binding_run _ _ _ _ _ _ _ _ P E) as (u&z0&(vs&F&H)&T).
   destruct T as [(w&h&->&_&K&_)|(_&<-&_)].
   + exact (IH _ B (Meter.later s x w u) _ _ (from_end _ _ _ _ _ P H) K).
   + exact (M _ L _ _ _ _ P H).
 - intros s v t P E. destruct (GradeRules.raised _ _ _ _ _ E) as (w&U&_).
   injection U as X Y;subst. rewrite (proj2 (bool_decide_spec _) eq_refl) in A. discriminate.
Qed.


Definition unit D name :=match FLOOKUP installed name with
 | Some (_, (p,_))=>scan D p
 | _=>false end.
Definition add D name :environment :=
 if unit D name then fun (j:funname)=>if decide (j=name) then true else D j else D.
Lemma more D name :valid D->valid (add D name).
Proof.
 intros M key0 H. unfold add in H. destruct (unit D name) eqn:B;[|exact (M _ H)].
 destruct (decide _) as [->|];[|exact (M _ H)].
 intros s vs v t P (p&loc&returnShape&A&F&_). unfold lookup_code in A;unfold unit in B.
 destruct (FLOOKUP _ _) as [[ps [q sh]]|];[|discriminate A].
 destruct (_ && _)%bool;[|discriminate A]. injection A as V0 U T;subst p.
 exact (proof _ M _ B (Meter.entry s loc) _ _ P F).
Qed.
From Candidate Require Import InputGuard.
Definition initial :environment :=fun name=>bool_decide (name=trapName).
Lemma start :valid initial.
Proof.
 intros name H. unfold initial in H;apply bool_decide_spec in H;subst.
 intros s vs v t P (p&loc&returnShape&A&[F _]&_). rewrite (trap_lookup _ _ _ _ A) in F.
 exact (Trap.no_trap _ _ _ F).
Qed.
Definition table :=fold_left add FeeTable.ordering initial.
Lemma pool :valid table.
Proof.
 unfold table. generalize start. generalize initial. generalize FeeTable.ordering.
 induction l as [|name names IH];intros D A;[exact A|apply IH,more,A].
Qed.

Lemma move_safe :NoEvmErr.safe PrologueCode.move.
Proof. apply pool. vm_cast_no_check (eq_refl true). Qed.
