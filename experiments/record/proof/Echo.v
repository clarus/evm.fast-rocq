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
From Candidate.Round Require Import Mapped Meter FiniteWalk Projected.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Import panLang.
Definition erase s := set_clock 0 s.
Lemma remove k s : set_clock k (erase s) = set_clock k s.
Proof. reflexivity. Qed.
Lemma align p s r u t z v :
 erase s=erase t ->
 evaluate (p,s)=(r,u) -> r<>Some panSem.TimeOut ->
 evaluate (p,t)=(z,v) -> z<>Some panSem.TimeOut ->
 z=r /\ erase u=erase v.
Proof.
 intros A B C D E.
 pose proof (evaluate_add_clock_eq _ _ _ _ (clock t) (conj B C)) as X.
 pose proof (evaluate_add_clock_eq _ _ _ _ (clock s) (conj D E)) as Y.
 rewrite <- (remove _ s), A,remove,N.add_comm in X.
 rewrite X in Y. split;[symmetry;exact (f_equal fst Y)|exact (f_equal (fun pair=>erase (snd pair)) Y)].
Qed.
Lemma together e p s t u : erase s=erase t ->
 turn e p s u -> done e p t ->
 exists v,turn e p t v /\ erase u=erase v.
Proof.
 intros A [[w [W [B C]]] [r [E H]]] F.
 assert (K:eval t e=Some (ValWord w)).
 { unfold erase in A. rewrite <- (eval_set_clock 0 t),<- A,eval_set_clock. exact W. }
 unfold done in F. rewrite evaluate_unfold in F;cbn [evaluate_body] in F.
 unfold ValWord in K. rewrite K,B in F. destruct (clock t=?0) eqn:L;[exfalso;apply F;reflexivity|].
 rewrite fix_clock_evaluate in F.
 destruct (evaluate (p,dec_clock t)) as [z v] eqn:G.
 assert (R:r<>Some panSem.TimeOut) by (intro Y;subst;contradiction).
 assert (T:z<>Some panSem.TimeOut) by (intro Y;subst;apply F;reflexivity).
 destruct (align p (dec_clock s) r u (dec_clock t) z v A E R G T) as [-> P].
 exists v;split;[split;[exists w|exists r];auto|exact P].
Qed.
Theorem priced e p b size (J:VM->VM->Prop) (stamp:VM->VM->N->Prop) :
 Meter.finite p b ->
 (forall s,proper s->J s s) ->
 (forall a s t,J a s->turn e p s t -> J a t /\ exists x,stamp a t x) ->
 (forall a s x,stamp a s x->x<size) ->
 (forall a s t x,J a s ->J a t -> stamp a s x ->stamp a t x->erase s=erase t) ->
 (forall a s t x,erase s=erase t -> stamp a s x->stamp a t x) ->
 Meter.finite (While e p) ((size+2)*(1+b)).
Proof.
 intros B I H L X Y. apply (limited e p b size J stamp);try assumption.
 intros a s t u x A C D E T F.
 destruct (together _ _ _ _ _ (X _ _ _ _ A C D E) T F) as [v [P Q]].
 destruct (H _ _ _ A T) as [_ [y U]].
 exists v,y;split;[exact P|split;[exact U|exact (Y _ _ _ _ Q U)]].
Qed.
