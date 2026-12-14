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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope Upstream ClassRates ClassFollow SmallReserve SmallCall SmallBook.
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


Fixpoint cost T p:=
 match p with
 | Seq l r=>cost T l+cost T r
 | If _ l r=>N.max (cost T l) (cost T r)
 | Dec _ _ _ a=>cost T a
 | DecCall _ _ f _ a=>T f+cost T a
 | Call _ f _=>T f
 | _=>0 end.
Definition estimate D E:=diff (inspect D) (inspect E).
Lemma see D E T :InspectCap.quiet D ->tracks D E T->forall p,estimate D E p (cost T p).
Proof.
 intros Z M. fix IH 1. intros p s L.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |c f args|x sh f args q| | | | | | |];
 cbn [inspect cost];try apply N.le_0_l.
 - destruct (eval s e) as [v|] eqn:V;[|apply N.le_0_l].
   destruct (bool_decide _) eqn:B;[|apply N.le_0_l]. apply bool_decide_spec in B.
   exact (IH q _ (Successor.next _ _ _ _ L (Seen.scope _ _ _ _ _ _ V B))).
 - apply SmallCall.plus.
   + exact (IH p _ (Successor.next _ _ _ _ L (lhs _ _ _))).
   + destruct (evaluate (p,s)) as [[r|] t] eqn:V;[apply N.le_0_l|].
     exact (IH q _ (Successor.next _ _ _ _ L (rhs _ _ _ _ V))).
 - destruct (eval s e) as [[[w]| | ]|] eqn:W;try apply N.le_0_l.
   pose proof (Successor.next _ _ _ _ L (Seen.choice _ _ _ _ _ W)) as B.
   destruct (negb _);[eapply N.le_trans;[exact (IH p _ B)|apply N.add_le_mono_r,N.le_max_l]|
     eapply N.le_trans;[exact (IH q _ B)|apply N.add_le_mono_r,N.le_max_r]].
 - unfold InspectCap.quiet in Z;rewrite Z;apply N.le_0_l.
 - exact (SmallCall.probe _ _ _ _ _ _ M _ L).
 - exact (SmallCall.received _ _ _ _ _ _ _ _ _ _ _ M (IH q) s L).
Qed.
Definition one f b:Rates:=fun g=>if decide (f=g) then b else 0.
Lemma lift D E f fn b : FLOOKUP installed f=Witness.binding fn -> estimate D E (routine fn) b ->
 tracks (above D f) (above E f) (one f b).
Proof.
 intros B H g args p loc ret L s C. unfold one. cbn [calls above].
 destruct (decide _) as [X|X];[|apply N.le_0_l]. subst g.
 unfold lookup_code in L. rewrite B in L.
 destruct fn;try discriminate L. unfold Witness.binding in L.
 destruct (_ && _)%bool in L;[|discriminate L]. injection L as F U K. subst p. exact (H s C).
Qed.
Lemma raised D E f fn b p : FLOOKUP installed f=Witness.binding fn -> estimate D E (routine fn) b ->
 cost (one f b) p=b->estimate (above D f) (above E f) p b.
Proof.
 intros C H K. pose proof (see (above D f) _ _ eq_refl (lift _ _ _ _ _ C H) p) as M. rewrite K in M. exact M.
Qed.
