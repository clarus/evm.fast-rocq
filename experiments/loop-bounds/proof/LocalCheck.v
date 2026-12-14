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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Section Check.
Variable known:funname->bool.
Fixpoint valid p :=
 match p with
 | Skip=>true
 | Assign Local _ e|panLang.Return e=>expression e
 | Primitive _ _ xs=>LocalExpr.arguments xs
 | Seq l r=>valid l && valid r
 | If e l r=>expression e && (valid l && valid r)
 | While e q | Dec _ _ e q=>expression e && valid q
 | Call None f xs | Call (Some (None,None)) f xs | Call (Some (Some (Local,_),None)) f xs=>
    known f && LocalExpr.arguments xs
 | DecCall _ _ f xs q=>known f && (LocalExpr.arguments xs && valid q)
 | _=>false end.
Hypothesis marked:forall f,known f=true->local_fn f.
Theorem correct p : valid p=true -> pure p.
Proof.
 induction p as [|x sh e q IH|k x e| | | | |p A q B|e p A q B|e q A| | |
 k f xs|x sh f xs q IH| | |e| | | | ];cbn [valid];try discriminate;
 intros H;repeat match goal with F:(_ && _)%bool=true|-_=>apply Bool.andb_true_iff in F as [? ?] end.
 all: try solve [apply LocalRun.skip|apply LocalRun.dec;auto|apply primitive;assumption|
  apply LocalRun.stop;assumption|apply LocalRun.seq;auto|apply LocalRun.branch;auto|
  apply LocalRun.loop;auto|apply dec_call;auto].
 - destruct k;[apply LocalRun.assign;assumption|discriminate].
 - destruct k as [[[[kind y]|] [handler|]]|];try discriminate;try destruct kind;try discriminate;
    apply Bool.andb_true_iff in H as [F G].
   + exact (call (Some (Some (Local,y))) _ _ (marked _ F) G I).
   + exact (call (Some None) _ _ (marked _ F) G I).
   + exact (call None _ _ (marked _ F) G I).
Qed.
End Check.
Fixpoint accepts (fs:list funname) f :=
 match fs with []=>false | g::gs=>if decide (f=g) then true else accepts gs f end.
Lemma recognized fs : List.Forall local_fn fs -> forall f,accepts fs f=true->local_fn f.
Proof.
 intros M f;induction M as [|h l X T IH];[intro B;discriminate B|].
 cbn [accepts]. destruct (decide _) as [->|];[intros;exact X|exact IH].
Qed.
Lemma prove fs f fn : FLOOKUP installed f=binding fn -> List.Forall local_fn fs ->
 valid (accepts fs) (routine fn)=true->local_fn f.
Proof.
 intros E H K. apply (LocalCall.bind f fn E). exact (correct _ (recognized _ H) _ K).
Qed.
