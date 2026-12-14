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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO HeaderReturn HeapRoom HeapFlow HeapTest Protected Carried BlockCode Subfields.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites CallTrace CallProof RootVisits PoolRule PoolBlock PoolGrow PoolGate PoolStart Spine SpineAlloc SpineWrite Scratch Trap PolyCode WorldFlow CellVars ArenaOrder ArenaFlow ArenaNew NoReturn Terminal NewPointer FrameNew FrameRefill ScalarGlobal FrameCongruence OpenCode.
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

Definition values s a b x y :=
 has child a s /\ has record b s /\ has kind (W 0) s /\ has parent x s /\ has msg y s.
Definition built m a b v :=v=V a /\ current m (FrameChain.frame a b) /\
 read m b 16=W 0 /\ Mapped.mapped b /\ ScalarGlobal.held FrameRefill.empty m.
Theorem body_ok s a b x y v t :proper s->globals_ok (image s)->values s a b x y->
 run fields s (Some (panSem.Return v)) t->built (image t) a b v.
Proof.
 intros P [[z Z] M] [A [B [K [X Y]]]] E.
 pose proof (ScalarGlobal.after _ _ _ _ _ M (proj1 E)) as R.
 destruct (OpenCode.store _ _ _ _ _ _ _ _ P B (var _ _ _ X) E)
  as (s1&C1&L1&T1&W0&H1).
 rewrite Cyclic.zero in W0.
 assert (B1:has record b s1) by exact (CellVars.read_set _ _ _ _ B L1).
 assert (Z1:gives s1 (Var Global cc) z) by (change (ptr (image s1) cc z);rewrite T1;exact Z).
 destruct (OpenCode.store _ _ _ _ _ _ _ _ C1 B1 Z1 H1) as (s2&C2&L2&T2&_&H2).
 rewrite L1 in L2.
 assert (B2:has record b s2) by exact (CellVars.read_set _ _ _ _ B L2).
 destruct (OpenCode.store _ _ _ _ _ _ _ _ C2 B2
  (var _ _ _ (CellVars.read_set _ _ _ _ K L2)) H2) as (s3&C3&L3&T3&_&H3).
 rewrite L2 in L3.
 assert (B3:has record b s3) by exact (CellVars.read_set _ _ _ _ B L3).
 destruct (OpenCode.store _ _ _ _ _ _ _ _ C3 B3
  (var _ _ _ (CellVars.read_set _ _ _ _ Y L3)) H3) as (s4&C4&L4&T4&_&H4).
 rewrite L3 in L4.
 destruct (OpenCode.finish s4 _ _ _ _ (CellVars.read_set _ _ _ _ A L4)
   (CellVars.read_set _ _ _ _ B L4) H4) as [-> [I F]].
 split;[reflexivity|split;[exact I|split;[|auto]]].
 assert (D:read (image s4) b 16=W 0).
 { rewrite T4,T3,FrameStore.elsewhere by lia. apply FrameStore.same. }
 unfold read;cbn [image mem]. rewrite F;exact D.
Qed.
Theorem filled s a b x y v t :proper s->globals_ok (image s)->values s a b x y->
 run fill s (Some (panSem.Return v)) t->built (image t) a b v.
Proof.
 intros C P X E. destruct (NoReturn.last zero _ _ _ _ eq_refl E) as (u&B&G).
 destruct (FrameCall.regular _ _ _ _ C B) as (vs&d&K&[w Y]&->).
 exact (body_ok (set_locals (locals s) d) a b x y _ _ (from_end s _ _ _ _ C Y)
   (OpenCode.transfer _ _ _ _ _ P Y) X G).
Qed.
Lemma distinct a b :Buffer.area a 280->w2n b+104<=w2n a->FrameChain.separate (FrameChain.frame a b).
Proof.
 intros [X _] Y i j H K L. cbn [exec cont] in L.
 apply (f_equal (@w2n 64)) in L. rewrite !Cyclic.small_add in L by lia. lia.
Qed.
Lemma complete m a b v :Buffer.area a 280->w2n b+104<=w2n a->built m a b v->
 v=V a /\ FrameChain.chain m (FrameChain.frame a b) [].
Proof.
 intros A B [-> [C [D [_ X]]]].
 split;[reflexivity|split;[exact C|split]].
 - constructor;[exact (distinct _ _ A B)|intros g0 F;contradiction|constructor].
 - split;[constructor;exact D|exact X].
Qed.
