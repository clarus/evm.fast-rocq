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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow SavedLists RecordIO ReadOnly FiniteWalk Projected Echo Falls Octets Meter Scoped MoreCode BlockCode InsertCode TrieCost Erode Orbit InsertState DeletePrice InsertLocal InsertMemory.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Implicit Types (m n:Mem) (w z a b:word 64).
Import WordData.
Definition next_values w t :=
 has go (W 1) t /\ has rName w t /\
 exists a b c,has nn b t /\ has ns a t /\ has nl c t /\ memory t a=Word b.
Definition produced s w t:=dead t \/ Erode.link s t /\ next_values w t.
Definition work p := forall s t w,proper s->dead s->has node w s->
 evaluate (p,s)=(None,t)->produced s w t.
Definition fresh x:= x<>go /\ x<>node /\ x<>rName /\ x<>nn /\ x<>ns /\ x<>nl.
Lemma unbind x s u v w : fresh x -> Erode.link s u ->produced u w v->
 produced s w (Contract.restore x s v).
Proof.
 intros [G [N [R [A [B C]]]]] L [D|[M [J [K (a&b&c&H&I&X&Y)]]]].
 - left;apply after_scope;assumption.
 - right;split;[exact (Erode.trans _ _ _ L M)|].
   split;[apply after_scope;assumption|]. split;[apply after_scope;assumption|].
   exists a,b,c;repeat split;try (apply after_scope;assumption);exact Y.
Qed.
Lemma local x sh e p : fresh x->work p ->work (Dec x sh e p).
Proof.
 intros X H s t w C D Wd E. destruct X as [A [B X]].
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|discriminate E]. destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r u] eqn:F. injection E as U V;subst r t.
 eapply (unbind x s (set_var x v s));[unfold fresh;auto|exact (Erode.id s)|].
 apply H;[exact C|apply fresh_scope;assumption|apply fresh_scope;assumption|exact F].
Qed.
Lemma call x sh f xs p : fresh x-> ReadOnly.pure f ->work p ->work (DecCall x sh f xs p).
Proof.
 intros X P H s t w C D Wd E. destruct X as [A [B X]].
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|discriminate E].
 rewrite (proj1 C) in E. destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|discriminate E].
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a| | ]|] u] eqn:F;try discriminate E.
 destruct (_ && _)%bool;[|discriminate E].
 destruct (evaluate (p,_)) as [r v] eqn:K. injection E as U V;subst t r.
 eapply (unbind x s (Carried.update s x a u));[unfold fresh;auto| |].
 - apply Erode.silent. exact (P _ _ _ _ L (set_locals loc (dec_clock s)) _ _ C F).
 - apply H;[exact (proper_end _ _ _ _ F C)|apply fresh_scope;[exact A|exact D]|
   apply fresh_scope;[exact B|exact Wd]|exact K].
Qed.
Lemma branch e p q : work p->work q->work (If e p q).
Proof.
 intros P Q s t w C D H E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[z]| | ]|];try discriminate E.
 destruct (negb _);[apply P|apply Q];assumption.
Qed.
Lemma stop p : Carried.keeps go p->work p.
Proof.
 intros A s t w C D H E. left;unfold dead,has;rewrite (A _ _ E);exact D.
Qed.
Lemma seq p q : preserves go p=true -> preserves node p=true ->
 (forall s t,proper s->evaluate (p,s)=(None,t)->Erode.link s t) ->work q->work (Seq p q).
Proof.
 intros A B M H s t w C D X E. destruct (AtZero.join _ _ _ _ E) as [u [F G]].
 assert (Y:dead u) by (unfold dead,has;rewrite (Carried.base _ _ A _ _ F);exact D).
 assert (Z:has node w u) by (unfold has;rewrite (Carried.base _ _ B _ _ F);exact X).
 destruct (H u t w (proper_end _ _ _ _ F C) Y Z G) as [U|[J K]];
 [left;exact U|right;split;[exact (Erode.trans _ _ _ (M _ _ C F) J)|exact K]].
Qed.
