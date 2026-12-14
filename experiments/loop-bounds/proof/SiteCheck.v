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
From Candidate.VisitBounds Require Import Completion Unpack Seen Successor Population Lexical LexicalScan LexicalPlan DispatchCount CountVisit CallProof .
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

Fixpoint audit C p :bool:=
 match p with
 | Seq l r|If _ l r=>(audit C l && audit C r)%bool
 | Dec _ _ _ l|While _ l=>audit C l
 | DecCall _ _ f es l=>(C f es && audit C l)%bool
 | Call k f es=>(C f es && match k with Some (_,Some (_,(_,q)))=>audit C q|_=>true end)%bool
 | _=>true end.
Definition certified C :Prop := (audit C Reduced.entry && forallb (fun d=>audit C (routine d)) guestAst)%bool=true.
Definition environment C (env:Env) :=forall nm ps p ret,
 FLOOKUP env nm=Some (ps,(p,ret))->audit C p=true.
Lemma added C ds :forallb (fun d=>audit C (routine d)) ds=true->
 forall env,environment C env->environment C (install ds env).
Proof.
 induction ds as [|d ds IH];[auto|]. cbn [forallb].
 rewrite Bool.andb_true_iff. intros [G A] env H.
 destruct d;cbn [install];apply IH;try assumption.
 intros nm args p ret E. rewrite FLOOKUP_UPDATE in E.
 destruct (decide _) as [X|X];[subst|eapply H;eassumption].
 injection E as <- <- <-. exact G.
Qed.
Local Transparent installed.
Lemma audit_all C f (vs:list (v 64)) p loc ret:certified C->
 lookup_code installed f vs=Some (p,(loc,ret))->audit C p=true.
Proof.
 intros M E. apply Bool.andb_true_iff in M as [_ A].
 assert (T:environment C installed).
 { apply (added _ _ A). intros nm ps q r0 H;rewrite FLOOKUP_EMPTY in H;discriminate. }
 unfold lookup_code in E. destruct (FLOOKUP _ _) as [[ps [q sh]]|] eqn:L;[|discriminate].
 destruct (_ && _)%bool;[|discriminate]. injection E as U V0 T0. subst q. exact (T _ _ _ _ L).
Qed.
Local Opaque installed.
Theorem reached C p s :certified C->visited p s->audit C p=true.
Proof.
 intros M V. induction V as [i s k o e0 G P C0 F|p s x t H IH E].
 - apply Bool.andb_true_iff in M;tauto.
 - pose proof (proj1 (Seen.ok _ _ (accessible _ _ H))) as X.
   destruct E;cbn [audit] in IH;repeat rewrite Bool.andb_true_iff in IH;try tauto.
   + destruct (negb _);tauto.
   + eapply audit_all;[exact M|rewrite <-X;eassumption].
   + eapply audit_all;[exact M|rewrite <-X;eassumption].
Qed.
