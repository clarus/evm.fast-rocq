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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubWrite SubStep.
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
Import FrameFields Quartet Buffer ByteView WordData.
Implicit Types (i j k len high level low count:N) (big:bool).
Import Degree CellVars.
Import Degree CellVars WordData.
Import CellCall WordData.
Implicit Types (off db:N) (coef:v 64).
Import SubCode.
Import SubWrite.
Import SubStep.

Definition prefix a i m n := limited a (i*32) m n.
Lemma included_slot a i j m n : full a ->i<13->i<j->limited (loc a i) 32 m n->prefix a j m n.
Proof. intros A B H K;unfold prefix;eapply Buffer.enlarge;[| |exact K];rewrite (pos _ _ A B);lia. Qed.
Lemma untouched a i j m n : full a->i<=j->j<13->prefix a i m n->read n (loc a j)=read m (loc a j).
Proof.
 intros A B C D. apply cell;[exact (aligned _ _ A C)|]. eapply away;[|exact D]. left.
 rewrite (pos _ _ A C);lia.
Qed.
Lemma widen a i m n : i<=13->prefix a i m n->limited a 416 m n.
Proof. intros A H;unfold prefix in H;eapply Buffer.enlarge;[| |exact H];lia. Qed.
Definition last a b coef off db m n :=
 prefix a (off+db+1) m n /\
 difference coef (read m (loc a (off+db))) (read m (loc b db)) (read n (loc a (off+db))).
Lemma earlier a b coef off db m n o i :
 full a->full b->Buffer.separate a b->off+db<13->i<db->
 limited (loc a (off+i)) 32 m n -> last a b coef off db n o ->last a b coef off db m o.
Proof.
 intros A B H K I X [P D].
 pose proof (included_slot a (off+i) (off+db) _ _ A ltac:(lia) ltac:(lia) X) as M.
 split.
 - exact (Buffer.join _ _ _ _ _ (included_slot a (off+i) (off+db+1) _ _ A ltac:(lia) ltac:(lia) X) P).
 - rewrite (untouched _ _ _ _ _ A (N.le_refl _) K M) in D.
   pose proof (Buffer.apart _ _ _ _ H (widen a (off+db) _ _ ltac:(lia) M)) as Y.
   rewrite (Buffer.at_slot b db _ _ B ltac:(lia) Y) in D. exact D.
Qed.
Definition loop := While cond first.
Lemma checked a b coef off db i s : position_at a b coef off db i s->off+db<13->i<=db+1->
 Contract.test s cond (i<=?db).
Proof.
 intros [[_ [_ [_ [_ X]]]] I] A B. apply WordData.atleast;[exact X|exact I|lia|lia].
Qed.
Lemma walk a b coef off db i s r t : full a->full b->Buffer.separate a b->off+db<13->
 proper s->position_at a b coef off db i s->i<=db->run loop s r t ->
 r=None /\ last a b coef off db (memory s) (memory t).
Proof.
 intros A B H K. remember (db-i) as len eqn:J;revert i s J.
 induction len as [len IH] using (well_founded_induction N.lt_wf_0).
 intros i s J C X I E.
 pose proof (checked _ _ _ _ _ _ _ X K ltac:(lia)) as L. rewrite (proj2 (N.leb_le _ _) I) in L.
 destruct (LoopCases.enter _ _ _ _ _ L E) as (z&u&F&Y).
 destruct (SubStep.step (dec_clock s) _ _ a b coef off db i C A ltac:(lia) X F) as [-> [T [W0 D]]].
 destruct (N.eq_dec i db) as [-> |U].
 - pose proof (checked _ _ _ _ _ _ _ T K ltac:(lia)) as R.
   rewrite (proj2 (N.leb_gt (db+1) db) ltac:(lia)) in R.
   destruct (LoopCases.leave _ _ _ _ _ R Y) as [-> ->].
   split;[reflexivity|split;[exact (included_slot a (off+db) (off+db+1) _ _ A K ltac:(lia) W0)|exact D]].
 - destruct (IH (db-(i+1)) ltac:(lia) (i+1) u eq_refl (outcome_ok _ (dec_clock s) _ _ C F) T ltac:(lia) Y) as [R V0].
   split;[exact R|exact (earlier a b coef off db _ _ _ i A B H K ltac:(lia) W0 V0)].
Qed.
