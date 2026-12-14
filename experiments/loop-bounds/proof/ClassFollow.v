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
From Candidate.Round Require Import Mapped Charge Progress Meter MeterCall Stream Ledger Catalogue Counts Weights Four Classes Groups TinyWeights Bands Attach Wrapped MeasuredPhase.
From Candidate Require Import GasBilling FeeTable Reduced RollOption.
From Stdlib Require Import List.
Import ListNotations.
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope Upstream ClassRates.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances.
Implicit Types (r z:option (result 64)).
Implicit Types (A:Sample) (e:exp 64).
Implicit Types (xs:list instance).

Section Scan.
Variable rule:Scheme.
Variable sites:list instance.
Variable select:N->N.
Hypothesis allowed:lives sites.
Definition tag B f m : Table :=
 match amounts B f with
 | Some _=>m
 | None => match FLOOKUP installed f with
   | Some (_, (p,_))=>match fee observe_all (amounts B) p with
     | Some _=>let r:=ClassRates.bound rule sites select (amounts B) m p in fun g=>if decide (f=g) then r else m g
     | None=>m end
   | None=>m end end.
Theorem step B f D m : fits D m ->
 fits (Groups.advance observe_all select B f D) (tag B f m).
Proof.
 intros M. unfold tag,Groups.advance.
 destruct (amounts B f);[assumption|].
 destruct (FLOOKUP installed f) as [[ps [p sh]]|] eqn:J;[|assumption].
 destruct (fee observe_all (amounts B) p) as [b|] eqn:V;[|assumption].
 intros g n H args q loc ret L;cbn [calls]. destruct (decide _) as [X|X].
 - subst g. unfold lookup_code in L. rewrite J in L. destruct (_ && _)%bool in L;[|discriminate L].
   injection L as U Y Z. subst q. exact (ClassRates.prove rule sites select (amounts B) m D allowed M p n H).
 - exact (M g n H args q loc ret L).
Qed.
Fixpoint follow fs B m :=
 match fs with
 | []=>m
 | f::gs=>follow gs (extend observe_all B f) (tag B f m) end.
Theorem agree fs B D m : fits D m ->
 fits (grouped observe_all select fs B D) (follow fs B m).
Proof.
 revert B D m. induction fs as [|f fs IH];intros B D m M;[exact M|].
 apply IH,step,M.
Qed.
Definition zero : Table := fun _=>Some 0.
Definition limits := follow FeeTable.ordering origin zero.
Theorem correct : fits (route_for select) limits.
Proof.
 refine (agree FeeTable.ordering origin blank zero _). intros f b E args p loc ret L s H. apply N.le_0_l.
Qed.
Definition result := top limits (routine guestFn_run_attempt).
Local Opaque limits route_for.
Theorem sound b : result=Some b->StageBudget (debt (route_for select)) b.
Proof.
 intros C. exact (EntryScope.budget _ _ (EntryScope.see (route_for select) limits
      (Upstream.clear_route select) correct (routine guestFn_run_attempt) b C)).
Qed.
End Scan.
