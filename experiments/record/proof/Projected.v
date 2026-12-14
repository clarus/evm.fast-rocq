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
From Candidate.Round Require Import Mapped Meter FiniteWalk.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FunSize Numbered.
From Stdlib Require Import List.
Section Path.
Context (e:exp 64) (body:prog 64).
Context (J:VM->Prop) (stamp:VM->N->Prop) (size:N).
Hypothesis safe : forall s t,J s->turn e body s t -> J t /\ exists a,stamp t a.
Hypothesis small : forall s a,stamp s a->a<size.
Hypothesis forward : forall s t u x, J s ->J t->stamp s x->stamp t x->
 turn e body s u -> done e body t ->
 exists v y,turn e body t v /\ stamp u y /\ stamp v y.
Lemma compare s n : moves e body s n -> forall t m x,moves e body t m -> J s -> J t ->
 stamp s x -> stamp t x -> (n<=m)%nat.
Proof.
 intros M. induction M as [|s u n D T M IH];intros a m x K U V W X;[lia|].
 destruct (forward s a u x U V W X T (finished _ _ _ _ K)) as [v [y [G [A B]]]].
 destruct K as [t _ F|t z m _ C R];[exfalso;exact (F v G)|].
 pose proof (unique _ _ _ _ _ C G) as E;subst z.
 specialize (IH v m y R (proj1 (safe _ _ U T)) (proj1 (safe _ _ V G)) A B);lia.
Qed.
Definition mark a n := exists s,J s /\ stamp s a /\ moves e body s (N.to_nat n).
Lemma fixed x n m : mark x n -> mark x m -> n=m.
Proof.
 intros [s [U [W M]]] [t [V [X K]]].
 pose proof (compare _ _ M _ _ _ K U V W X).
 pose proof (compare _ _ K _ _ _ M V U X W). lia.
Qed.
Lemma previous x n : mark x (N.succ n) -> 0<n -> exists y,mark y n.
Proof.
 intros [s [U [W M]]] _. rewrite N2Nat.inj_succ in M. inversion M;subst.
 match goal with T:turn e body _ _ |- _ =>
   destruct (safe _ _ U T) as [V [y Y]]; exists y; eexists;split;[exact V|split;eassumption] end.
Qed.
Lemma steps s n : J s -> moves e body s n -> N.of_nat n<=1+size.
Proof.
 intros U M. destruct M as [|s t n _ T M];[lia|].
 destruct (safe _ _ U T) as [V [a A]].
 set (l:=List.map N.of_nat (seq 0 (N.to_nat size))).
 assert (K:mark a (N.of_nat n)).
 { unfold mark;rewrite Nat2N.id;eauto 6. }
 assert (H:forall y k,mark y k -> In y l).
 { intros y k [u [_ [Y _]]]. specialize (small u y Y).
   apply in_map_iff. exists (N.to_nat y). split;[apply N2Nat.id|apply in_seq;lia]. }
 pose proof (length_price mark fixed previous l _ _ H K) as L.
 unfold l,count in L; rewrite length_map,length_seq,N2Nat.id in L;lia.
Qed.
End Path.
Theorem limited e p b size (J:VM->VM->Prop) (stamp:VM->VM->N->Prop) :
 Meter.finite p b ->
 (forall s,proper s->J s s) ->
 (forall a s t,J a s->turn e p s t -> J a t /\ exists x,stamp a t x) ->
 (forall a s x,stamp a s x->x<size) ->
 (forall a s t u x, J a s ->J a t->stamp a s x->stamp a t x->
 turn e p s u -> done e p t ->
 exists v y,turn e p t v /\ stamp a u y /\ stamp a v y) ->
 Meter.finite (While e p) ((size+2)*(1+b)).
Proof.
 intros B H T A F s r t P E R.
 destruct (account _ _ _ B _ _ _ P E R) as [n [M L]].
 pose proof (steps _ _ (J s) (stamp s) size (T s) (A s) (F s) _ _ (H s P) M).
 unfold none;nia.
Qed.
