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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode.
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

Lemma restored s t key v keys :
 CellVars.apart (key::keys) (set_var key v s) t->CellVars.apart keys s (restore key s t).
Proof.
 intros M key0 Y. cbn [restore set_locals locals]. rewrite FLOOKUP_pan_res_var_thm.
 destruct (decide _) as [X|X];[subst;reflexivity|].
 rewrite (M key0 ltac:(cbn;intuition congruence)).
 cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma after_store s a off i v r t : full a->off+i<13->position a off i s->
 data s lhs v->shape_of v=four->run write s r t->
 effect a off i (eq v) s r t /\ CellVars.apart [ix] s t.
Proof.
 intros A B H D S E. pose proof (SubCode.at_slot _ _ _ _ H) as X.
 pose proof (aligned _ _ A B) as K. pose proof (CellVars.field _ _ _ D) as Y.
 destruct (LoopCases.seq _ _ _ _ _ (fun z u T=>proj1 (StoreFour.effect _ _ _ _ _ _ _ X Y S K T)) E) as (u&F&G).
 destruct (StoreFour.effect _ _ _ _ _ _ _ X Y S K F) as [_ [L [M N0]]].
 pose proof (proj2 (proj2 (passed _ _ _ _ _ L H))) as I.
 destruct (LoopCases.set _ _ _ _ _ _ (add_n _ _ _ _ _ (var _ _ _ I) (lit_ok u 1)) G) as [-> ->].
 split.
 - split;[reflexivity|split;[apply WordData.local|split;[exact M|symmetry;exact N0]]].
 - apply CellVars.under;[left;reflexivity|apply CellVars.same;exact L].
Qed.
Definition difference_at a off i v s :=
 LocalCall.value CellCall.sub [read (memory s) (loc a (off+i));v].
Lemma subtracts s v r t a off i : proper s->position a off i s->
 data s lhs (read (memory s) (loc a (off+i)))->data s product v->
 run subtract s r t->
 r=None /\ proper t /\ memory t=memory s /\
 (exists v1,difference_at a off i v s v1 /\ shape_of v1=four /\ locals t=locals (set_var lhs v1 s)).
Proof.
 intros C H X Y E. refine (CellCall.after _ _ _ _ _ _ _ _ C pure_fq_sub sub_four _ E).
 cbn [OPT_MMAP eval ref]. unfold data in X,Y;rewrite X,Y;reflexivity.
Qed.
Lemma stored s v r t a off i : proper s->full a->off+i<13->position a off i s->
 data s lhs (read (memory s) (loc a (off+i)))->data s product v->
 run (Seq subtract write) s r t->
 effect a off i (difference_at a off i v s) s r t /\ CellVars.apart [lhs;ix] s t.
Proof.
 intros C A B H X Y E.
 destruct (LoopCases.seq _ _ _ _ _ (fun z u T=>proj1 (subtracts _ _ _ _ _ _ _ C H X Y T)) E)
 as (u&F&G).
 destruct (subtracts _ _ _ _ _ _ _ C H X Y F) as [_ [P [L (v1&M&V0&R)]]].
 assert (D:position a off i u).
 { eapply passed;[exact R|]. apply SubCode.set;[discriminate|discriminate|discriminate|exact H]. }
 assert (U:data u lhs v1) by (unfold data;rewrite R;apply CellVars.put).
 destruct (after_store _ _ _ _ _ _ _ A B D U V0 G) as [[Z [I [O K]]] T].
 split.
 - rewrite L in O. split;[exact Z|split;[exact I|split;[exact O|rewrite <-K;exact M]]].
 - intros key J. rewrite (T key ltac:(cbn in J;tauto)),R.
   cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);[subst;cbn in J;tauto|reflexivity].
Qed.
