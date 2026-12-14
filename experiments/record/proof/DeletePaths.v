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
From Candidate.Round Require Import Mapped Charge Progress WordData Affine Access Contract Invoke Iteration Guards HeaderReturn Carried AtZero DigitFlow ScratchForty HeapFlow HeapTest Protected DeleteFrame.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition go:=strlit "go".
Definition stopped s:=has go (W 0) s.
Definition proceeds p:=forall s t,proper s->stopped s->evaluate (p,s)=(None,t)->
 stopped t \/ height t<height s.
Lemma unchanged p : motion unitUp go p=Some false -> proceeds p.
Proof. intros M s t _ G E;left;exact (shrinks _ _ M _ _ _ G E). Qed.
Lemma combine p q : motion unitUp go p=Some false -> Protected.flow arena p ->
 proceeds q ->proceeds (Seq p q).
Proof.
 intros M A B s t C G E. destruct (AtZero.join _ _ _ _ E) as [u [F T]].
 pose proof (B _ _ (proper_end _ _ _ _ F C) (shrinks _ _ M _ _ _ G F) T) as H.
 rewrite (kept _ _ _ A C F) in H;exact H.
Qed.
Lemma choose e p q : proceeds p -> proceeds q ->proceeds (If e p q).
Proof.
 intros A B s t C G E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try discriminate E.
 destruct (negb _);[exact (A _ _ C G E)|exact (B _ _ C G E)].
Qed.
Lemma result x p s t v u : x<>go->proceeds p->proper u->stopped s->height u=height s ->
 evaluate (p,Carried.update s x v u)=(None,t) ->
 stopped (restore x s t) \/ height (restore x s t)<height s.
Proof.
 intros D A C G H E. destruct (A (Carried.update s x v u) t C
   (fresh_scope go x _ (set_locals (locals s) u) v D G) E) as [Z|Z].
 - left;apply after_scope;assumption.
 - right;rewrite <-H;exact Z.
Qed.
Lemma dec x sh e p : x<>go->proceeds p->proceeds (Dec x sh e p).
Proof.
 intros D A s t C G E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|discriminate E]. destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [z u] eqn:F;injection E as R T;subst z t.
 exact (result x p s u v s D A C G eq_refl F).
Qed.
Lemma called x sh f xs p : x<>go->Protected.safe arena f->proceeds p->
 proceeds (DecCall x sh f xs p).
Proof.
 intros D P A s t C G E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|discriminate E]. rewrite (proj1 C) in E.
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|discriminate E].
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |v| | ]|] u] eqn:F;try discriminate E.
 destruct (_ && _)%bool;[|discriminate E].
 destruct (evaluate (p,_)) as [z h] eqn:J. injection E as R T;subst z t.
 apply (result x p s h v u D A (proper_end _ _ _ _ F C) G);[|exact J].
 unfold height. rewrite (P _ _ _ _ L (set_locals loc (dec_clock s)) _ _ C F);reflexivity.
Qed.
Lemma push x p : Protected.flow arena p ->footprint x p ->
 proceeds (DecCall x One ScratchForty.name [lit 40] p).
Proof.
 intros A B s t C G E. destruct (Carried.action _ _ _ _ _ _ _ E) as (a&u&v&->&F&D&K).
 destruct (F _ _ (call_price s C)) as (U&_&w&Y&->&Z).
 set (m:=Carried.update s x (V (next w)) u) in *.
 assert (J:proper m) by exact U.
 assert (X:has x (next w) m) by apply WordData.local.
 right;change (height v<height s). rewrite (kept _ _ _ A J K),(seen s w Y),(seen m (next w) Z).
 exact (lower _ (B _ _ _ J X K)).
Qed.
Ltac free := eapply (Protected.proof _ _ intact);vm_compute;reflexivity.
Ltac derive :=
 first [apply unchanged;reflexivity|
        apply push;[free|do 2 (apply DeleteFrame.prefix;[reflexivity|]);apply touched,scalar_const]|
        apply dec;[discriminate|derive]|
        apply called;[discriminate|apply intact;vm_compute;reflexivity|derive]|
        apply combine;[reflexivity|free|derive]|
        apply choose;derive].
