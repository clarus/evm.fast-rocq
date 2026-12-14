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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population InspectCap Boundaries EntryScope Upstream ClassRates ClassFollow SmallReserve .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances Knowledge CheckCode Bindings .
Implicit Types (r z:option (panSem.result 64)).
Implicit Types (A:Sample) (e:exp 64).
Implicit Types (xs:list instance).

Implicit Types (E:Policy) (h:Info) (a b k n:N) (x:varname) (f:funname).
Import SmallReserve.


Definition Rates := funname->N.
Implicit Types (T:Rates).
Definition tracks D E T:=forall f (args:list (v 64)) p loc ret,
 lookup_code installed f args=Some (p,(loc,ret))->diff (calls D f) (calls E f) p (T f).
Lemma lookup D E T f s g args p loc ret :
 tracks D E T->lookup_code (code s) f args=Some (p,(loc,ret))->
 live g s->edge g s p (Meter.entry s loc) ->
 calls D f p (Meter.entry s loc)<=T f+calls E f p (Meter.entry s loc).
Proof.
 intros M V L H. rewrite (proj1 (ok _ _ L)) in V.
 exact (M _ _ _ _ _ V _ (Successor.next _ _ _ _ L H)).
Qed.
Lemma probe D E T c f args:tracks D E T->
 forall s,live (Call c f args) s->Meter.probe D f args s<=T f+Meter.probe E f args s.
Proof.
 intros M s L. unfold Meter.probe. destruct (OPT_MMAP _ _) as [vs|] eqn:V;[|apply N.le_0_l].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:G;[|apply N.le_0_l].
 destruct (clock s=?0) eqn:Z;[apply N.le_0_l|].
 exact (lookup _ _ _ _ _ _ _ _ _ _ M G L (invoke _ _ _ _ _ _ _ _ V G Z)).
Qed.
Lemma plus a b (l r x y:N) :l<=a+x->r<=b+y->l+r<=a+b+(x+y).
Proof. lia. Qed.
Lemma scoped h s t x v : facts h s->facts (replace h x None) (Meter.later s x v t).
Proof. intros M. apply shifted;[exact M|discriminate]. Qed.
Lemma received D E T x sh f args p (U V:Sample) b:
 tracks D E T->diff U V p b->forall s,live (DecCall x sh f args p) s->
 (match OPT_MMAP (eval s) args with
  | Some vs=>match lookup_code (code s) f vs with
   | Some (q,(loc,ret))=>if clock s=?0 then 0 else
        calls D f q (Meter.entry s loc) +
        match evaluate (q,Meter.entry s loc) with
        | (Some (panSem.Return z),u)=>
           if andb (bool_decide (shape_of z=sh)) (bool_decide (shape_of z=ret))
           then U p (Meter.later s x z u) else 0
        | _=>0 end
   | _=>0 end
  | _=>0 end)<=T f+b+
 (match OPT_MMAP (eval s) args with
  | Some vs=>match lookup_code (code s) f vs with
   | Some (q,(loc,ret))=>if clock s=?0 then 0 else
        calls E f q (Meter.entry s loc) +
        match evaluate (q,Meter.entry s loc) with
        | (Some (panSem.Return z),u)=>
           if andb (bool_decide (shape_of z=sh)) (bool_decide (shape_of z=ret))
           then V p (Meter.later s x z u) else 0
        | _=>0 end
   | _=>0 end
  | _=>0 end).
Proof.
 intros M H s L. destruct (OPT_MMAP _ _) as [vs|] eqn:A;[|apply N.le_0_l].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:G;[|apply N.le_0_l].
 destruct (clock s=?0) eqn:Z;[apply N.le_0_l|]. apply plus.
 - exact (lookup _ _ _ _ _ _ _ _ _ _ M G L (invokeLet _ _ _ _ _ _ _ _ _ _ A G Z)).
 - destruct (evaluate (q,_)) as [[[| | | |v| | ]|] u] eqn:R;try apply N.le_0_l.
   destruct (_ && _)%bool eqn:B;[|apply N.le_0_l].
   exact (H _ (Successor.next _ _ _ _ L (resume _ _ _ _ _ _ _ _ _ _ _ _ A G Z R B))).
Qed.
