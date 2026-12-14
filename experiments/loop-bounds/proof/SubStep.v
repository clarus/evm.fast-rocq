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
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubWrite.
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

Lemma loaded s v r t a off i : proper s->full a->off+i<13->position a off i s->
 data s product v->run third s r t->
 effect a off i (difference_at a off i v s) s r t /\ CellVars.apart [ix] s t.
Proof.
 intros C A B H Y E. destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v1&u&X&_&F&->).
 rewrite (Quartet.reading _ _ _ _ (SubCode.at_slot _ _ _ _ H) X) in F.
 set (s0:=set_var lhs (read (memory s) (loc a (off+i))) s) in *.
 assert (D:position a off i s0) by (apply SubCode.set;[discriminate|discriminate|discriminate|exact H]).
 assert (Y0:data s0 product v) by (apply CellVars.other;[discriminate|exact Y]).
 destruct (stored s0 v _ _ a off i C A B D (CellVars.put _ _ _) Y0 F) as [[Z [I [O K]]] T].
 split.
 - split;[exact Z|split;[apply FrameFields.save;[discriminate|exact I]|split;[exact O|exact K]]].
 - apply (restored _ _ lhs (read (memory s) (loc a (off+i))));exact T.
Qed.
Definition difference_at_slot a b coef off i s :=
 difference coef (read (memory s) (loc a (off+i))) (read (memory s) (loc b i)).
Lemma multiplied s r t a b coef off i : proper s->full a->off+i<13->position a off i s->
 data s scalar coef->data s rhs (read (memory s) (loc b i))->run second s r t->
 effect a off i (difference_at_slot a b coef off i s) s r t /\ CellVars.apart [ix] s t.
Proof.
 intros C A B H X Y E.
 assert (K:OPT_MMAP (eval s) [ref scalar;ref rhs]=Some [coef;read (memory s) (loc b i)])
 by (cbn [OPT_MMAP eval ref];unfold data in X,Y;rewrite X,Y;reflexivity).
 destruct (CellCall.pure_call _ _ _ _ _ _ _ _ _ C pure_fq_mul K E) as (v&u&h&P&_&D&M&_&F&->).
 set (s0:=Meter.later s product v u) in *.
 assert (T:position a off i s0) by (unfold s0,Meter.later;apply SubCode.set;[discriminate|discriminate|discriminate|exact H]).
 destruct (loaded s0 v _ _ _ _ _ D A B T (CellVars.put _ _ _) F) as [[Z [I [O L]]] R].
 split.
 - split;[exact Z|split;[apply FrameFields.save;[discriminate|exact I]|split]].
   + change (memory u=memory s) in M. rewrite <-M;exact O.
   + exists v;split;[exact P|].
     unfold difference_at in L. change (memory s0=memory s) in M;rewrite M in L;exact L.
 - exact (CellVars.enter _ _ _ _ _ _ R).
Qed.
Definition tick a b coef off db i s r t :=
 r=None /\ position_at a b coef off db (i+1) t /\
 limited (loc a (off+i)) 32 (memory s) (memory t) /\
 difference_at_slot a b coef off i s (read (memory t) (loc a (off+i))).
Theorem step s r t a b coef off db i : proper s->full a->off+i<13->position_at a b coef off db i s->
 run first s r t->tick a b coef off db i s r t.
Proof.
 intros C A B H E. pose proof (start _ _ _ _ _ _ _ H) as J.
 pose proof (proj1 H) as L. destruct H as [[D [G [Q0 [K V0]]]] I].
 destruct (Unpack.scope _ _ _ _ _ _ _ E) as (v1&u&X&_&F&->).
 rewrite (Quartet.reading _ _ _ _ (addr _ _ _ _ _ G (var _ _ _ I)) X) in F.
 set (s0:=set_var rhs (read (memory s) (loc b i)) s) in *.
 assert (T:position a off i s0) by (apply SubCode.set;[discriminate|discriminate|discriminate|exact J]).
 assert (O:data s0 scalar coef) by (apply CellVars.other;[discriminate|exact Q0]).
 destruct (multiplied s0 _ _ a b coef off i C A B T O (CellVars.put _ _ _) F) as [[Z [W0 [Y R]]] M].
 split;[exact Z|split;[|split;[exact Y|exact R]]].
 apply (SubCode.next _ _ _ _ _ _ _ _ L);[exact (CellVars.close _ _ _ _ _ _ M eq_refl)|].
 apply FrameFields.save;[discriminate|exact W0].
Qed.
