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
From Candidate.VisitBounds Require Import Completion.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Definition independent (x:exp 64) :=
 forall s t,locals s=locals t->eval s x=eval t x.
Definition separate_args (xs:list (exp 64)) := forall s t,locals s=locals t->
  OPT_MMAP (eval s) xs = OPT_MMAP (eval t) xs.
Fixpoint local_expr (fuel:nat) (x:exp 64) :=
 match fuel with
 | O=>false
 | S n=>match x with
  | Const _|Var Local _|BytesInWord=>true
  | RField _ y=>local_expr n y
  | Cmp _ a b|Shift _ a b=>local_expr n a && local_expr n b
  | Op _ ys|Panop _ ys|panLang.RStruct ys=>List.forallb (local_expr n) ys
  | _=>false end
 end.
Lemma map_eq (f:exp 64->bool) :
 (forall x,f x=true->independent x) ->
 forall xs,List.forallb f xs=true -> separate_args xs.
Proof.
 intros A xs. induction xs as [|x l IH];[intros;intro;intros;reflexivity|].
 cbn [List.forallb]. intros H s t L;apply Bool.andb_true_iff in H as [X Y].
 cbn [OPT_MMAP];rewrite (A _ X _ _ L),(IH Y _ _ L);reflexivity.
Qed.
Lemma sounds n : forall x,local_expr n x=true -> independent x.
Proof.
 induction n as [|n IH];[intros;discriminate|].
 destruct x;cbn [local_expr];try discriminate;intros A ss tt H;cbn [eval];try reflexivity;
 try solve [destruct v;[cbn;rewrite H;reflexivity|discriminate]];
 try solve [rewrite (map_eq _ IH _ A ss tt H);reflexivity];
 try solve [rewrite (IH _ A ss tt H);reflexivity];
 try solve [apply Bool.andb_true_iff in A as [L R];rewrite (IH _ L ss tt H),(IH _ R ss tt H);reflexivity].
Qed.
Definition expression := local_expr 24.
Definition arguments := List.forallb expression.

Lemma expr x : expression x=true -> independent x.
Proof. exact (sounds _ x). Qed.
Lemma args xs : arguments xs=true -> separate_args xs.
Proof. exact (map_eq expression expr xs). Qed.
