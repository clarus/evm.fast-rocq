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
From Candidate.VisitBounds Require Import Completion Unpack VisitCap Seen Successor Population.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table) (B:Book).
From Candidate.Round Require Import Syntax Allowances.
Implicit Types (r z:option (result 64)).
Implicit Types (A:Sample) (e:exp 64).

Definition fits D m := forall f b,m f=Some b->forall (args:list (v 64)) p loc ret,
 lookup_code installed f args=Some (p,(loc,ret))->spent (calls D f) p b.
Lemma lookup D m f b s g args p loc ret :
 fits D m -> m f=Some b -> lookup_code (code s) f args=Some (p,(loc,ret))->
 live g s->edge g s p (Meter.entry s loc) -> calls D f p (Meter.entry s loc)<=b.
Proof.
 intros M A V L H. rewrite (proj1 (ok _ _ L)) in V.
 exact (M _ _ A _ _ _ _ V _ (Successor.next _ _ _ _ L H)).
Qed.
Lemma probe D m k f xs b : fits D m -> m f=Some b ->
 forall s,live (Call k f xs) s->Meter.probe D f xs s<=b.
Proof.
 intros M A s L. unfold Meter.probe. destruct (OPT_MMAP _ _) as [args|] eqn:V;[|apply N.le_0_l].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:G;[|apply N.le_0_l].
 destruct (clock s=?0) eqn:Z;[apply N.le_0_l|].
 exact (lookup _ _ _ _ _ _ _ _ _ _ M A G L (invoke _ _ _ _ _ _ _ _ V G Z)).
Qed.
Lemma declared A x sh e q b : spent A q b->forall s,live (Dec x sh e q) s ->
 (match eval s e with
 | Some v=>if bool_decide (sh=shape_of v) then A q (set_var x v s) else 0
 | _=>0 end)<=b.
Proof.
 intros H s L. destruct (eval s e) as [v|] eqn:E;[|apply N.le_0_l].
 destruct (bool_decide _) eqn:T;[|apply N.le_0_l]. apply bool_decide_spec in T.
 exact (H _ (Successor.next _ _ _ _ L (Seen.scope _ _ _ _ _ _ E T))).
Qed.
Lemma sequence A p q a b : spent A p a->spent A q b->forall s,live (Seq p q) s ->
 A p s+match evaluate (p,s) with (None,u)=>A q u | _=>0 end<=a+b.
Proof.
 intros H K s L. apply N.add_le_mono;[apply H;exact (Successor.next _ _ _ _ L (lhs _ _ _))|].
 destruct (evaluate (p,s)) as [[z|] u] eqn:E;[apply N.le_0_l|].
 exact (K _ (Successor.next _ _ _ _ L (rhs _ _ _ _ E))).
Qed.
Lemma branch A e p q a b : spent A p a->spent A q b->forall s,live (If e p q) s ->
 (match eval s e with
 | Some (Val (Word w))=> if negb (bool_decide (w=n2w 0)) then A p s else A q s
 | _=>0 end)<=N.max a b.
Proof.
 intros H K s L. destruct (eval s e) as [[[w]| | ]|] eqn:E;try apply N.le_0_l.
 pose proof (Successor.next _ _ _ _ L (Seen.choice _ _ _ _ _ E)) as R.
 destruct (negb _);[eapply N.le_trans;[exact (H s R)|apply N.le_max_l]|
   eapply N.le_trans;[exact (K s R)|apply N.le_max_r]].
Qed.
Lemma binding A D m x sh f xs q a b : fits D m ->m f=Some a->spent A q b->
 forall s,live (DecCall x sh f xs q) s ->
 (match OPT_MMAP (eval s) xs with
  | Some args=>match lookup_code (code s) f args with
   | Some (p,(loc,ret))=>if clock s=?0 then 0 else
        calls D f p (Meter.entry s loc) +
        match evaluate (p,Meter.entry s loc) with
        | (Some (panSem.Return z),u)=>
           if andb (bool_decide (shape_of z=sh)) (bool_decide (shape_of z=ret))
           then A q (Meter.later s x z u) else 0
        | _=>0 end
   | _=>0 end
  | _=>0 end)<=a+b.
Proof.
 intros M H K s L. destruct (OPT_MMAP _ _) as [args|] eqn:V;[|apply N.le_0_l].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:G;[|apply N.le_0_l].
 destruct (clock s=?0) eqn:Z;[apply N.le_0_l|]. apply N.add_le_mono.
 - exact (lookup _ _ _ _ _ _ _ _ _ _ M H G L (invokeLet _ _ _ _ _ _ _ _ _ _ V G Z)).
 - destruct (evaluate (p,_)) as [[[| | | |v| | ]|] u] eqn:E;try apply N.le_0_l.
   destruct (_ && _)%bool eqn:B;[|apply N.le_0_l].
   exact (K _ (Successor.next _ _ _ _ L (resume _ _ _ _ _ _ _ _ _ _ _ _ V G Z E B))).
Qed.
