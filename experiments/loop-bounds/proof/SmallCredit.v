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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope Upstream ClassRates ClassFollow SmallReserve SmallCall SmallCode .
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


Theorem program xs k m T D E:lives xs->tracks D E T->forall p h s,facts h s->live p s->
 Classes.counts observe_all small m D p s<=fixed xs k m T h p+residual xs k m T E h p s.
Proof.
 intros M A. fix IH 1. intros p h s F L.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |c f args|x sh f args q| | | | | | |];
 cbn [Classes.counts fixed residual];try apply N.le_0_l.
 - destruct (eval s e) as [v|] eqn:V;[|apply N.le_0_l].
   destruct (bool_decide _) eqn:B;[|apply N.le_0_l]. apply bool_decide_spec in B.
   exact (IH q _ _ (known_dec _ _ _ _ _ F V) (Successor.next _ _ _ _ L (Seen.scope _ _ _ _ _ _ V B))).
 - apply SmallCall.plus.
   + exact (IH p _ _ F (Successor.next _ _ _ _ L (lhs _ _ _))).
   + destruct (evaluate (p,s)) as [[r|] t] eqn:V;[apply N.le_0_l|].
     exact (IH q _ _ (update_ok _ _ _ _ F V) (Successor.next _ _ _ _ L (rhs _ _ _ _ V))).
 - destruct (eval s e) as [[[w]| | ]|] eqn:W;try apply N.le_0_l.
   pose proof (Successor.next _ _ _ _ L (Seen.choice _ _ _ _ _ W)) as B.
   destruct (negb _);[eapply N.le_trans;[exact (IH p _ _ F B)|apply N.add_le_mono_r,N.le_max_l]|
     eapply N.le_trans;[exact (IH q _ _ F B)|apply N.add_le_mono_r,N.le_max_r]].
 - unfold split_fee,turn. refine (SmallReserve.priced _ _ _ _ _ _ _ _ _ M F L _).
   intros u H. specialize (IH q _ _ (blank_ok u) H). rewrite <-N.add_assoc. apply N.add_le_mono_l,IH.
 - destruct c as [[vk [[id [y q]]|]]|];try exact (SmallCall.probe _ _ _ _ _ _ A _ L).
   destruct (OPT_MMAP _ _) as [vs|] eqn:V;[|apply N.le_0_l].
   destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:G;[|apply N.le_0_l].
   destruct (clock s=?0) eqn:Z;[apply N.le_0_l|]. apply SmallCall.plus.
   + exact (SmallCall.lookup _ _ _ _ _ _ _ _ _ _ A G L (invoke _ _ _ _ _ _ _ _ V G Z)).
   + destruct (evaluate (p,_)) as [[[| | | | |eid v| ]|] u] eqn:R;try apply N.le_0_l.
     destruct (bool_decide _) eqn:X;[|apply N.le_0_l]. destruct (FLOOKUP _ _) eqn:J;[|apply N.le_0_l].
     destruct (_ && _)%bool eqn:B;[|apply N.le_0_l].
     exact (IH q _ _ (blank_ok _) (Successor.next _ _ _ _ L
       (Seen.caught _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V G Z R X J B))).
 - destruct (OPT_MMAP _ _) as [vs|] eqn:V;[|apply N.le_0_l].
   destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:G;[|apply N.le_0_l].
   destruct (clock s=?0) eqn:Z;[apply N.le_0_l|]. apply SmallCall.plus.
   + exact (SmallCall.lookup _ _ _ _ _ _ _ _ _ _ A G L (invokeLet _ _ _ _ _ _ _ _ _ _ V G Z)).
   + destruct (evaluate (p,_)) as [[[| | | |v| | ]|] u] eqn:R;try apply N.le_0_l.
     destruct (_ && _)%bool eqn:B;[|apply N.le_0_l].
     exact (IH q _ _ (SmallCall.scoped _ _ _ _ _ F) (Successor.next _ _ _ _ L (resume _ _ _ _ _ _ _ _ _ _ _ _ V G Z R B))).
Qed.
