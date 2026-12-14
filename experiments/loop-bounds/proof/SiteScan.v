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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof SiteCheck.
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
Import asm panLang.
Implicit Types (i j k n:N).
Import CountVisit.
Implicit Types (id f:funname) (C:funname->list (exp 64)->bool).
Definition called xs C :=forall f es (vs:list (v 64)) s p loc ret,
 C f es=true->OPT_MMAP (eval s) es=Some vs->lookup_code installed f vs=Some (p,(loc,ret))->
 live p (Meter.entry s loc)->scan xs p (Meter.entry s loc).
Lemma enter xs C p s q t :called xs C->audit C p=true->
 live p s->scan xs p s->edge p s q t->scan xs q t.
Proof.
 intros M D0 L H A. pose proof (Seen.ok _ _ L) as P.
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
 - rewrite (proj1 P) in D. cbn [audit] in D0;apply Bool.andb_true_iff in D0 as [X _].
   exact (M _ _ _ _ _ _ _ X V D T0).
 - rewrite (proj1 P) in D. cbn [audit] in D0;apply Bool.andb_true_iff in D0 as [X _].
   exact (M _ _ _ _ _ _ _ X V D T0).
 - rewrite (proj1 P) in D. apply bool_decide_spec in F;subst eid.
   eapply H;[exact V|exists p,loc,ret;split;[exact D|]].
   split;[split;[exact J|split;discriminate]|exact Logic.I].
 - rewrite (proj1 P) in D. eapply H;[exact V|exists p,loc,ret;split;[exact D|]].
   split;[split;[exact J|apply finished]|exact Logic.I].
Qed.

Definition initial xs C :=SiteCheck.certified C /\
 LexicalScan.checked xs Reduced.entry /\ called xs C.
Theorem reachable xs C p s :initial xs C->visited p s->scan xs p s.
Proof.
 intros [R [U M]] V. induction V as [i s k o e0 G P C0 F|p s x t H IH E].
 - apply U;exact (Seen.start _ _ _ _ _ G P C0 F).
 - exact (enter _ _ _ _ _ _ M (SiteCheck.reached _ _ _ R H) (accessible _ _ H) IH E).
Qed.
Theorem attained xs C e p n :initial xs C->Allowances.cap xs (While e p)=Some n->
 times (While e p) n.
Proof. intros M H s L. exact (proj1 (reachable _ _ _ _ M (proj1 L) L) n H). Qed.


Definition target xs C id:=forall es (vs:list (v 64)) s p loc ret,
 C id es=true->OPT_MMAP (eval s) es=Some vs->lookup_code installed id vs=Some (p,(loc,ret))->
 live p (Meter.entry s loc)->scan xs p (Meter.entry s loc).
Local Transparent installed.
Theorem run xs C id root:CallProof.complete xs id root=true->
 SiteCheck.certified C->target xs C id->initial xs C.
Proof.
 intros M A R. unfold CallProof.complete in M. apply Bool.andb_true_iff in M as [H D].
 split;[exact A|split;[intros s _;apply Lexical.quiet,H|]].
 assert (T:CallProof.environment xs id (fun _=>False) installed).
 { apply (CallProof.added _ _ _ root);[intros s L B;contradiction|exact D|].
   intros nm ps p ret E;rewrite FLOOKUP_EMPTY in E;discriminate. }
 intros f es vs s p loc ret X V E B. destruct (decide (f=id)) as [->|N0].
 - exact (R _ _ _ _ _ _ X V E B).
 - unfold lookup_code in E. destruct (FLOOKUP _ _) as [[ps [q sh]]|] eqn:L;[|discriminate].
   destruct (_ && _)%bool;[|discriminate]. injection E as U V0 T0. subst q. exact (T _ _ _ _ L _ B N0).
Qed.
Local Opaque installed.
