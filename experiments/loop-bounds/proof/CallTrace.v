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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances Cyclic SavedLists RecordIO.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan FrameCode FrameFields FrameChain FrameVisits FrameContract FrameStore FrameCall LoopCases CallSites.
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


Lemma site name K p s q t :CallSites.starts name K->live p s->
 CallSites.require name K p s->edge p s q t->CallSites.require name K q t.
Proof.
 intros [_ M] L H A. pose proof (Seen.ok _ _ L) as C.
 pose proof (Successor.next _ _ _ _ L A) as T0. destruct A as
  [p q s|p q s t J|e p q s w W|x sh e p s v W J|e p s G|e p s z t G J B|
   k f es s args p loc ret V D Z|x sh f es q s args p loc ret V D Z|
   k id x q f es s args p loc ret eid v sh u V D Z J F B I0|x sh f es q s args p loc ret v u V D Z J F].
 - exact (proj1 H).
 - exact (proj2 H t (conj J normal)).
 - destruct (negb _);[exact (proj1 H)|exact (proj2 H)].
 - exact (H v W J).
 - exact (H (dec_clock s)).
 - exact H.
 - rewrite (proj1 C) in D. exact (M _ _ _ _ _ D (Meter.entry s loc) T0).
 - rewrite (proj1 C) in D. exact (M _ _ _ _ _ D (Meter.entry s loc) T0).
 - rewrite (proj1 C) in D. apply bool_decide_spec in F;subst eid.
   eapply (proj2 H);[exact V|exists p,loc,ret;split;[exact D|]].
   split;[split;[exact J|split;discriminate]|exact Logic.I].
 - rewrite (proj1 C) in D. eapply (proj2 H);[exact V|exists p,loc,ret;split;[exact D|]].
   split;[split;[exact J|apply finished]|exact Logic.I].
Qed.

Theorem reach name K p s :CallSites.starts name K->visited p s->CallSites.require name K p s.
Proof.
 intros M V. induction V as [i s k o e0 G P C F|p s x t H IH E].
 - apply (proj1 M);exact (Seen.start _ _ _ _ _ G P C F).
 - exact (site _ _ _ _ _ _ M (accessible _ _ H) IH E).
Qed.
Definition called xs name K :=forall (f:funname) (vs:list (v 64)) p loc ret,
 lookup_code installed f vs=Some (p,(loc,ret))->forall s,live p s->
 (f=name->K (image s))->scan xs p s.
Lemma enter xs name K p s q t :called xs name K->CallSites.require name K p s->
 live p s->scan xs p s->edge p s q t->scan xs q t.
Proof.
 intros M D0 L H A. pose proof (Seen.ok _ _ L) as C.
 pose proof (Successor.next _ _ _ _ L A) as T0. destruct A as
  [p q s|p q s t J|e p q s w W|x sh e p s v W J|e p s G|e p s z t G J B|
   k f es s args p loc ret V D Z|x sh f es q s args p loc ret V D Z|
   k id x q f es s args p loc ret eid v sh u V D Z J F B I0|x sh f es q s args p loc ret v u V D Z J F].
 - exact (proj1 H).
 - exact (proj2 H t (conj J normal)).
 - destruct (negb _);[exact (proj1 H)|exact (proj2 H)].
 - exact (H v W J).
 - exact (proj2 (H L) s (here _ _ _) L G).
 - assert (O:orbit e p s t) by (eapply there;[constructor|exact G|exact J|exact B]).
   intros U;split;[exact (Lexical.after _ _ _ _ _ (proj1 (H L)) O)|].
   intros u E. exact (proj2 (H L) u (append _ _ _ _ _ O E)).
 - rewrite (proj1 C) in D. exact (M _ _ _ _ _ D (Meter.entry s loc) T0 (proj1 D0)).
 - rewrite (proj1 C) in D. exact (M _ _ _ _ _ D (Meter.entry s loc) T0 (proj1 D0)).
 - rewrite (proj1 C) in D. apply bool_decide_spec in F;subst eid.
   eapply H;[exact V|exists p,loc,ret;split;[exact D|]].
   split;[split;[exact J|split;discriminate]|exact Logic.I].
 - rewrite (proj1 C) in D. eapply H;[exact V|exists p,loc,ret;split;[exact D|]].
   split;[split;[exact J|apply finished]|exact Logic.I].
Qed.

Definition initial xs name K :=CallSites.starts name K /\
 LexicalScan.checked xs Reduced.entry /\ called xs name K.
Theorem reachable xs name K p s :initial xs name K->visited p s->scan xs p s.
Proof.
 intros [R [U M]] V. induction V as [i s k o e0 G P C F|p s x t H IH E].
 - apply U;exact (Seen.start _ _ _ _ _ G P C F).
 - exact (enter _ _ _ _ _ _ _ M (reach _ _ _ _ R H) (accessible _ _ H) IH E).
Qed.
Theorem attained xs name K e p n :initial xs name K->Allowances.cap xs (While e p)=Some n->
 times (While e p) n.
Proof. intros M H s L. exact (proj1 (reachable _ _ _ _ _ M (proj1 L) L) n H). Qed.
