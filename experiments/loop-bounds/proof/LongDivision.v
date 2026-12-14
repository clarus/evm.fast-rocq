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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit Stream Syntax Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan DegreeResult CellCall SubCode SubStep SubLoop SubResult Segment DegreeLoop Leading EuclidCode DegreeSigned.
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
Import Degree CellVars CellCall Quartet WordData.
Implicit Types (lead linv:v 64).
Import Leading.
Implicit Types (gate:N) (quot:word 64).
Import EuclidCode.
Import EuclidCode Degree Leading.

Definition geometry a b quot := full a /\ full b /\ full quot /\
 Buffer.separate a b /\ Buffer.separate quot a /\ Buffer.separate quot b.
Definition variables a b quot gate linv s :=
 has r0 a s /\ has r1 b s /\ has quo quot s /\ has d1 (raw gate) s /\ data s il linv.
Definition view a b quot gate linv level s :=
 variables a b quot gate linv s /\ has d0 (raw level) s.
Definition range gate level := 2<=gate<=level /\ level<=13.
Definition current a b quot gate big lead linv level k s :=
 view a b quot gate linv level s /\ be s=big /\
 top (memory s) b gate=lead /\ deg (memory s) big a level /\ key (memory s) a level=k.
Definition reduced a b quot gate level coef m n :=
 exists (mid:StoreMap),limited quot 416 m mid /\
 SubLoop.last a b coef (level-gate) (gate-1) mid n.
Lemma difference a b quot gate level m n coef big :
 geometry a b quot->range gate level->deg m big a level ->
 reduced a b quot gate level coef m n->
 top n b gate=top m b gate /\
 (exists (mid:StoreMap),deg mid big a level /\ SubLoop.prefix a level mid n /\
 top mid a level=top m a level /\ key mid a level=key m a level /\
 SubCode.difference coef (top m a level) (top m b gate) (top n a level)).
Proof.
 intros [A [B [C [D [X Y]]]]] [[K I] H] L [mid [U [P V0]]].
 replace (level-gate+(gate-1)) with (level-1) in P,V0 by lia.
 replace (level-1+1) with level in P by lia.
 pose proof (Buffer.apart _ _ _ _ X U) as R. pose proof (Buffer.apart _ _ _ _ Y U) as S.
 assert (T:top mid a level=top m a level) by (apply Buffer.at_slot;[exact A|lia|exact R]).
 assert (Z:top mid b gate=top m b gate) by (apply Buffer.at_slot;[exact B|lia|exact S]).
 split.
 - rewrite <-Z. apply Buffer.at_slot;[exact B|lia|].
   exact (Buffer.apart _ _ _ _ D (SubLoop.widen _ _ _ _ H P)).
 - exists mid;split;[exact (Degree.stable _ _ _ _ _ A R L)|].
   split;[exact P|split;[exact T|split;[exact (ByteView.hash_eq _ _ _ T)|]]].
   rewrite <-T,<-Z;exact V0.
Qed.
Lemma move a b quot gate linv s t : variables a b quot gate linv s->CellVars.apart [d0] s t->
 variables a b quot gate linv t.
Proof.
 intros [A [B [C [D E]]]] H. unfold variables;repeat split;
 first [eapply (CellVars.except _ _ _ _ _ H);[cbn;intuition discriminate|eassumption]|
 eapply (CellVars.value _ _ _ _ _ H);[cbn;intuition discriminate|eassumption]].
Qed.
Definition result a b quot gate linv level s r t :=
 r=None /\ CellVars.apart [d0] s t /\
 (exists low coef,has d0 (raw low) t /\ deg (memory t) (be s) a low /\
  LocalCall.value CellCall.mul [top (memory s) a level;linv] coef /\
  reduced a b quot gate level coef (memory s) (memory t)).
Lemma leads a b quot gate big lead linv level k s r t :
 geometry a b quot->range gate level->current a b quot gate big lead linv level k s->
 result a b quot gate linv level s r t->be t=be s->
 DegreeLoop.advances (Leading.relation a big lead linv)
  (current a b quot gate big lead linv) level k t.
Proof.
 intros H K [[B D] [E [L [M F]]]] [Z [Y (low&coef&T&U&V0&R)]] N0.
 rewrite E in U,N0. subst k lead.
 destruct (difference _ _ _ _ _ _ _ _ _ H K M R) as [S (mid&A&P&C&G&W0)].
 exists low,(key (memory t) a low). split.
 - split;[split;[exact (move _ _ _ _ _ _ _ B Y)|exact T]|auto].
 - rewrite <-G. assert (O:Leading.update (top (memory s) b gate) linv (top mid a level) (top (memory t) a level)).
   { rewrite C. exists coef;auto. }
   exact (Leading.link a big _ linv mid (memory t) level low (proj1 H) ltac:(unfold range in K;lia) A P O U).
Qed.
