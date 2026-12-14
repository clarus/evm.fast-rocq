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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Stream Syntax Allowances.
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical.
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

Definition checked xs p := forall s,live p s->scan xs p s.
Definition calls xs := forall f (vs:list (v 64)) p loc ret,
 lookup_code installed f vs=Some (p,(loc,ret))->checked xs p.
Lemma enter xs p s q t : calls xs->live p s ->scan xs p s->edge p s q t->scan xs q t.
Proof.
 intros M L H A. pose proof (Seen.ok _ _ L) as C.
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
   intros U;split;[exact (after _ _ _ _ _ (proj1 (H L)) O)|].
   intros u E. exact (proj2 (H L) u (append _ _ _ _ _ O E)).
 - rewrite (proj1 C) in D. exact (M _ _ _ _ _ D (Meter.entry s loc) T0).
 - rewrite (proj1 C) in D. exact (M _ _ _ _ _ D (Meter.entry s loc) T0).
 - rewrite (proj1 C) in D. apply bool_decide_spec in F;subst eid.
   eapply H;[exact V|exists p,loc,ret;split;[exact D|]].
   split;[split;[exact J|split;discriminate]|exact Logic.I].
 - rewrite (proj1 C) in D. eapply H;[exact V|exists p,loc,ret;split;[exact D|]].
   split;[split;[exact J|apply finished]|exact Logic.I].
Qed.
Definition initial xs := checked xs Reduced.entry /\ calls xs.
Theorem reachable xs p s : initial xs->visited p s ->scan xs p s.
Proof.
 intros [R M] V. induction V as [i s k o e0 G P C F|p s x t H IH E].
 - apply R;exact (Seen.start _ _ _ _ _ G P C F).
 - exact (enter _ _ _ _ _ M (accessible _ _ H) IH E).
Qed.
Theorem attained xs e p n : initial xs->cap xs (While e p)=Some n->times (While e p) n.
Proof.
 intros M H s L. exact (proj1 (reachable _ _ _ M (proj1 L) L) n H).
Qed.
Theorem all xs : initial xs ->(forall p n,In (p,n) xs->cap xs p=Some n)->
 (forall p n,In (p,n) xs->exists e q,p=While e q) -> lives xs.
Proof.
 intros M D H. apply Forall_forall. intros [p n] I0.
 destruct (H _ _ I0) as (e&q&->). exact (attained _ _ _ _ M (D _ _ I0)).
Qed.
