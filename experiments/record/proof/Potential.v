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
From Candidate.Round Require Import Mapped Meter Progress FiniteWalk Projected Echo Orbit Allowances Distinct.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
(* A local alternative to proving strict decrease at every turn.
   Each on-path state has a bounded potential and a bounded index.
   In a stretch of constant potential, equal indices determine the
   machine state apart from its source clock. *)
Section Segment.
Context (e:exp 64) (p:prog 64).
Implicit Types (r f:VM->N) (m n:N).
Definition window r f a m n:=
 (forall u,path e p a u ->r u<m /\ f u<n) /\
 (forall u v,path e p a u ->turn e p u v-> r v<=r u) /\
 (forall u v,path e p a u ->path e p u v->r v=r u-> f u=f v->erase u=erase v).
Lemma prior r a :
 (forall u v,path e p a u->turn e p u v->r v<=r u)->
 forall s t,path e p s t ->path e p a s ->r t<=r s.
Proof.
 intros M s t P;induction P as [|s u t T X I];intros A;[reflexivity|].
 eapply N.le_trans;[apply I;exact (then_step _ _ _ _ _ A T)|exact (M _ _ A T)].
Qed.
Lemma compose s u t : path e p s u->path e p u t->path e p s t.
Proof. intros A B;induction A;[assumption|eapply next;eauto]. Qed.
Lemma product a m n r f : window r f a m n -> image_bound e p a (m*n).
Proof.
 intros [L [M J]]. exists (fun s=>r s*n+f s). split.
 - intros u U. destruct (L _ U). nia.
 - intros u v U V H. destruct (L _ U). destruct (L _ (compose _ _ _ U V)).
   pose proof (prior _ _ M u v V U).
   assert (R:r v=r u).
   { destruct (N.eq_dec (r v) (r u)) as [Z|Z];auto.
     assert (K:(r v+1)*n<= r u*n) by (apply N.mul_le_mono_r;lia).
     rewrite N.mul_add_distr_r in K;lia. }
   apply J;try assumption;rewrite R in H;lia.
Qed.
Definition budget z :=
 exists m n,m*n<=z /\ (forall a,proper a -> exists r f,window r f a m n).
Lemma bound z : budget z->Allowances.enough (While e p) z.
Proof.
 intros (m&n&H&F). assert (C:Allowances.enough (While e p) (m*n)).
 { apply Distinct.limited;intros a P. destruct (F a P) as (r&f&W). exact (product _ _ _ _ _ W). }
 intros s k P M;exact (N.le_trans _ _ _ (C s k P M) H).
Qed.
End Segment.
Definition target p z :=match p with While e q=>budget e q z|_=>False end.
Theorem enough p z : target p z->Allowances.enough p z.
Proof. destruct p;try contradiction;apply bound. Qed.
