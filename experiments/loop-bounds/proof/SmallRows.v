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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope Upstream ClassRates ClassFollow SmallReserve SmallCall SmallCode SmallBook SmallTop SmallEntry HeavyRates HeavyClaim HeapBound Euclidean EuclidSites EuclidCode .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances Knowledge CheckCode Bindings LayerBound .
Implicit Types (r z:option (panSem.result 64)).
Implicit Types (A:Sample) (e:exp 64).
Implicit Types (xs:list instance).

Implicit Types (E:Policy) (h:Info) (a b k n:N) (x:varname) (f:funname).
Import SmallReserve.
Import SmallCall.
Implicit Types (T:Rates).
Import SmallCode.
Import SmallBook SmallTop.
Import SmallEntry.


(** Audit the very same charge used inside SmallCode.residual. For each
    function preserve the preorder of loops, including zero tariffs. *)
Section Audit.
Variable sites:list instance.
Variable ceiling:N.
Fixpoint walk m T h p : list N :=
 match p with
 | Seq l r=>List.app (walk m T h l) (walk m T (update h l) r)
 | If _ l r=>List.app (walk m T h l) (walk m T h r)
 | Dec x _ e q=>walk m T (replace h x (known h e)) q
 | While e q=>turn sites ceiling m T h e q :: walk m T Knowledge.blank q
 | Call (Some (_,Some (_,(_,q)))) _ _=>walk m T Knowledge.blank q
 | DecCall x _ _ _ q=>walk m T (replace h x None) q
 | _=>[] end.
Definition row B f T : list N:=
 match amounts B f,FLOOKUP installed f with
 | None,Some (_, (p,_))=>match fee observe_all (amounts B) p with
   | Some _=>walk (amounts B) T Knowledge.blank p
   | None=>[] end
 | _,_=>[] end.
Fixpoint rows fs B T : list (list N):=
 match fs with
 | []=>[]
 | f::gs=> row B f T :: rows gs (extend observe_all B f) (SmallBook.next sites ceiling B f T) end.
Definition board:=rows FeeTable.ordering origin SmallBook.zero.
End Audit.
Definition basics:=List.app (HeavyRates.caps HeavyClaim.tx HeavyClaim.fuel) EuclidSites.sites.
Lemma earned:times Allowances.frames HeavyClaim.fuel->Population.lives basics.
Proof.
 intros M. apply List.Forall_app. split;[exact (HeavyRates.lives _ _ HeapBound.transactions M)|exact Euclidean.all].
Qed.
