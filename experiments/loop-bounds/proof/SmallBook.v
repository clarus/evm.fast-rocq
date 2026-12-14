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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope Upstream ClassRates ClassFollow SmallReserve SmallCall SmallCode SmallCredit.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances Knowledge CheckCode Bindings .
Implicit Types (r z:option (panSem.result 64)).
Implicit Types (A:Sample) (e:exp 64).
Implicit Types (xs:list instance).

Implicit Types (E:Policy) (h:Info) (a b k n:N) (x:varname) (f:funname).
Import SmallReserve.
Import SmallCall.
Implicit Types (T:Rates).
Import SmallCode.


Section Prices.
Variable xs:list instance.
Variable k:N.
Hypothesis M:lives xs.
Definition next B f T : Rates:=
 match amounts B f with
 | Some _=>T
 | None =>match FLOOKUP installed f with
   | Some (_, (p,_))=>match fee observe_all (amounts B) p with
     | Some _=>let a:=SmallCode.fixed xs k (amounts B) T Knowledge.blank p in
          fun g=>if decide (f=g) then a else T g
     | None=>T end
   | None=>T end end.
Definition carry B f T E:=
 match amounts B f with
 | Some _=>E
 | None =>match FLOOKUP installed f with
   | Some (_, (p,_))=>match fee observe_all (amounts B) p with
     | Some _=>policy (fun g=>if decide (f=g) then
         fun _=>residual xs k (amounts B) T E Knowledge.blank p else calls E g) none
     | None=>E end
   | None=>E end end.
Theorem step B f D E T : tracks D E T -> tracks (Groups.advance observe_all small B f D)
 (carry B f T E) (next B f T).
Proof.
 intros A. unfold next,carry,Groups.advance.
 destruct (amounts B f);[assumption|].
 destruct (FLOOKUP installed f) as [[ps [p sh]]|] eqn:J;[|assumption].
 destruct (fee observe_all (amounts B) p) as [b|] eqn:V;[|assumption].
 intros g args q loc ret L;cbn [calls]. destruct (decide _) as [X|X].
 - subst g. unfold lookup_code in L. rewrite J in L. destruct (_ && _)%bool in L;[|discriminate L].
   injection L as U Y Z. subst q. intros s H.
   exact (SmallCredit.program xs k (amounts B) T D E M A p Knowledge.blank s (blank_ok s) H).
 - exact (A g args q loc ret L).
Qed.
Fixpoint price fs B T :=
 match fs with
 | []=>T
 | f::gs=>price gs (extend observe_all B f) (next B f T) end.
Fixpoint rest fs B T E :=
 match fs with
 | []=>E
 | f::gs=>rest gs (extend observe_all B f) (next B f T) (carry B f T E) end.
Theorem agree fs B D E T : tracks D E T -> tracks (grouped observe_all small fs B D)
 (rest fs B T E) (price fs B T).
Proof.
 revert B D E T. induction fs as [|f fs IH];intros B D E T A;[exact A|].
 apply IH,step,A.
Qed.
Definition zero:Rates:=fun _=>0.
Definition limits:=price FeeTable.ordering origin zero.
Definition unpaid:=rest FeeTable.ordering origin zero Meter.blank.
Theorem correct : tracks (route_for small) unpaid limits.
Proof.
 refine (agree FeeTable.ordering origin Meter.blank Meter.blank zero _).
 intros f args p loc ret L s H. apply N.le_0_l.
Qed.
Lemma quiet fs B T E : InspectCap.quiet E -> InspectCap.quiet (rest fs B T E).
Proof.
 revert B T E. induction fs as [|f fs IH];intros B T E A;[exact A|]. apply IH.
 unfold carry. destruct (amounts B f);[assumption|].
 destruct (FLOOKUP installed f) as [[ps [p sh]]|];[|assumption].
 destruct (fee observe_all (amounts B) p);[reflexivity|assumption].
Qed.
End Prices.
