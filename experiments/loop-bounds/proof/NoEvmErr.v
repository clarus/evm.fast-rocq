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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Triple Carried.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain FrameCongruence FrameRefund Grade GradeRules GradeInvoke GradeCheck GradeTable CoreWrites ChargeGas BasicGas CellVars TrieCode Stationary Trap Scratch Partition LowerWrite Saturating Reservoir Spill StateGas FuelMove InheritCode InheritError RefundChoice InheritCost FinishCode FinishLocals SwitchFrame InheritLogs ExpChecked PushChecked FinishGrade ReleaseMarks PaintCode PaintWord PaintLoop PaintEffect Buffer PushCode PushWorld ReturnCopy CopyStep ResumeRule ResumePaid ResumeBranch FinishResume.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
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
Import FrameCode FrameStore FrameFields FrameRefill FrameChain FrameCall Grade GradeTable.
Implicit Types (l:Level) (k n:N).
Implicit Types (Q:World->list Pair->Prop) (i j:N) (e:exp 64) (key:varname).
Import Saturating.
Import Reservoir.
Import Spill.
Import StateGas CoreWrites.
Import InheritCode.
Import RefundChoice.
Import InheritCost.
Import FinishCode.
Import FinishLocals.


Import FinishGrade.



Import ResumeRule.
Implicit Types (R:World->list Pair->Prop).
Import ResumePaid.

From Candidate Require Import FeeTable.

Definition safe name :=forall s vs v t,proper s->fails s name vs v t->False.
Definition sound p :=forall s v t,proper s->run p s (Some (Exception exception v)) t->False.
Definition silent p :=match p with
 | Skip|Assign _ _ _|Store _ _|StoreByte _ _|Break|Continue|panLang.Return _|Primitive _ _ _=>true
 | _=>false end.
Lemma atom p :silent p=true->sound p.
Proof.
 intros M s v t P [E H].
 destruct p as [| | | | | | | | | | | | | | | | | | | |];try discriminate M;
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
 repeat match type of E with context[match ?h with _ => _ end]=>destruct h;try discriminate end;
 try discriminate E.
Qed.
Lemma many e p :sound p->sound (While e p).
Proof.
 intros A s v t C [E H]. remember (clock s) as k eqn:J;revert s J C E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J C E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try discriminate E.
 destruct (negb _);[|discriminate E]. destruct (clock s=?0) eqn:B;[discriminate E|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [z u] eqn:F.
 pose proof (evaluate_clock _ _ _ _ F) as D. cbn [clock dec_clock set_clock] in D. apply N.eqb_neq in B.
 destruct z as [[]|];try discriminate E;
 try exact (IH (clock u) ltac:(lia) u eq_refl (proper_end _ _ _ _ F C) E).
 injection E as -> -> ->. exact (A (dec_clock s) _ _ C (conj F H)).
Qed.
Definition environment :=funname->bool.
Implicit Types (D:environment).
Fixpoint scan D p :=
 match p with
 | Dec _ _ _ q | While _ q => scan D q
 | DecCall _ _ name _ q => D name && scan D q
 | Call (Some (_,None)) name _|Call None name _=>D name
 | If _ p q|Seq p q=>scan D p && scan D q
 | _=>silent p end.
Definition valid D :=forall name,D name=true->safe name.
Lemma call name xs dst :safe name->sound (syntax dst name xs).
Proof.
 intros A s v t P E.
 destruct (Unpack.direct dst _ _ _ _ _ P E) as (u&z&(vs&F&D)&T).
 destruct T as [(w&->&K)|(_&<-&_)].
 - destruct dst as [[[[] j]|]|];cbn [called_post] in K;destruct K as [K _];discriminate K.
 - exact (A _ _ _ _ P D).
Qed.
Theorem proof D :valid D->forall p,scan D p=true->sound p.
Proof.
 intros M. fix IH 1.
 intros p A;destruct p as [|x sh e q|k y e| | | | |l q|e l q|e q| | |k name xs|x sh name xs q| | | | | | |];
 try solve [apply atom;exact A];cbn [scan] in A;try apply Bool.andb_true_iff in A as [L B].
 - intros s v t P E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (w&u&_&_&G&_).
   exact (IH _ A (set_var x w s) _ _ P G).
 - intros s v t P E. destruct (Unpack.separate _ _ _ _ _ E) as [[_ H]|(u&H&G)].
   + exact (IH _ L _ _ _ P H).
   + exact (IH _ B _ _ _ (outcome_ok _ _ _ _ P H) G).
 - intros s v t P E. destruct (FrameFields.fork _ _ _ _ _ _ E) as (w&_&U).
   destruct (negb _);[exact (IH _ L _ _ _ P U)|exact (IH _ B _ _ _ P U)].
 - exact (many _ _ (IH _ A)).
 - destruct k as [[dst [c0|]]|];[discriminate A|exact (call _ _ (Some dst) (M _ A))|exact (call _ _ None (M _ A))].
 - intros s v t P E. destruct (binding_run _ _ _ _ _ _ _ _ P E) as (u&z&(vs&F&H)&T).
   destruct T as [(w&h&->&_&K&_)|(_&<-&_)].
   + exact (IH _ B (Meter.later s x w u) _ _ (from_end _ _ _ _ _ P H) K).
   + exact (M _ L _ _ _ _ P H).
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
 intros s vs v t P (p&loc&ret&A&F&_). unfold lookup_code in A;unfold unit in B.
 destruct (FLOOKUP _ _) as [[ps [q sh]]|];[|discriminate A].
 destruct (_ && _)%bool;[|discriminate A]. injection A as V0 U T;subst p.
 exact (proof _ M _ B (Meter.entry s loc) _ _ P F).
Qed.
From Candidate Require Import InputGuard.
Definition initial :environment :=fun name=>bool_decide (name=trapName).
Lemma start :valid initial.
Proof.
 intros name H. unfold initial in H;apply bool_decide_spec in H;subst.
 intros s vs v t P (p&loc&ret&A&[F _]&_). rewrite (trap_lookup _ _ _ _ A) in F.
 exact (Trap.no_trap _ _ _ F).
Qed.
Definition table :=fold_left add FeeTable.ordering initial.
Lemma pool :valid table.
Proof.
 unfold table. generalize start. generalize initial. generalize FeeTable.ordering.
 induction l as [|name names IH];intros D A;[exact A|apply IH,more,A].
Qed.
Definition roots :=[refill;halt;restore;undo;release;drop;retdata;(strlit "log_append");(strlit "htab_union_into")].
Lemma cover :List.forallb table roots=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Opaque table.
Theorem closed name :In name roots->safe name.
Proof. intros H. apply pool. exact (proj1 (List.forallb_forall table roots) cover _ H). Qed.
Theorem returns_only name s vs r t :safe name->proper s->Trap.relevant r->from s name vs r t->
 exists v,r=Some (panSem.Return v).
Proof.
 intros M P T F. pose proof F as (_&_&_&_&_&C).
 destruct r as [[| | | |v|id v|u]|];try contradiction;[eauto|].
 cbn [Trap.relevant] in T;subst id. exfalso;exact (M _ _ _ _ P F).
Qed.
