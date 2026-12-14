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
From Candidate.Round Require Import Mapped Progress Under.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FlowCheck.
Definition Info := varname -> option (word 64).
Implicit Types (h:Info) (e:exp 64).
Definition blank : Info := fun _=>None.
Definition facts h s := forall x w,h x=Some w -> has x w s.
Lemma blank_ok s : facts blank s.
Proof. intros x w E;discriminate E. Qed.
Definition known h e :=
 match e with panLang.Const w => Some w | Var Local x=>h x | _=>None end.
Lemma known_ok h e s : facts h s -> forall w, known h e=Some w -> eval s e=Some (ValWord w).
Proof.
 intros A w B. destruct e;try discriminate B.
 - injection B as B;subst;reflexivity.
 - destruct v;[exact (A _ _ B)|discriminate B].
Qed.
Definition replace h (y:varname) z : Info := fun x => if decide (y=x) then z else h x.
Lemma shifted h s y v a : facts h s -> (forall w,a=Some w -> v=ValWord w) ->
 facts (replace h y a) (set_var y v s).
Proof.
 intros H D x w. unfold replace.
 destruct (decide _) as [->|N];[|intros J;exact (fresh_scope x y w s v N (H _ _ J))].
 intros L. specialize (D _ L);subst. unfold has. cbn [set_var locals set_locals].
 rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma known_dec h s x e v : facts h s -> eval s e=Some v ->
 facts (replace h x (known h e)) (set_var x v s).
Proof. intros A B. apply shifted;[assumption|]. intros w H. rewrite (known_ok _ _ _ A _ H) in B;congruence. Qed.
Definition keep h p : Info := fun x=>
 match h x with Some w=>match motion unitUp x p with Some false=>Some w | _=>None end | None=>None end.
Lemma keep_ok h p s t : facts h s -> evaluate (p,s)=(None,t) -> facts (keep h p) t.
Proof.
 intros A E x w. unfold keep. destruct (h x) eqn:B;[|discriminate].
 destruct (motion _ _ _) as [[|]|] eqn:M;try discriminate.
 intro C;injection C as C;subst. exact (proj2 (MotionProof.sound _ _ _ _ M _ _ _ _ (A _ _ B) E I)).
Qed.
Definition update h p : Info :=
 match p with
 | Assign Local y e => replace h y (known h e)
 | _ => keep h p end.
Lemma update_ok h p s t : facts h s -> evaluate (p,s)=(None,t) -> facts (update h p) t.
Proof.
 intros A E. destruct p;try exact (keep_ok _ _ _ _ A E).
 destruct v;[|exact (keep_ok _ _ _ _ A E)].
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s _) as [z|] eqn:J;[|discriminate E]. destruct (is_valid_value _ _ _ _);[|discriminate E].
 injection E as E;subst t;exact (known_dec _ _ _ _ _ A J).
Qed.
Definition start_at h signed x n := match h x with Some w=>index signed w | _=>n end.
Definition stop_at h signed p e n :=
 if fixed p e then match known h e with Some w=>index signed w | _=>n end else n.
Definition reserve h c p :=
 match c with
 | Rise a x e=>stop_at h a p e last - start_at h a x 0
 | Fall a x e=>start_at h a x last - stop_at h a p e 0 end.
Lemma start_ok h s a x : facts h s ->
 start_at h a x 0 <= value a x s <= start_at h a x last.
Proof.
 intros H. unfold start_at. destruct (h x) eqn:E.
 - rewrite (value_has _ _ _ _ (H _ _ E)). split;reflexivity.
 - split;[lia|]. unfold value. destruct (FLOOKUP _ _) as [[[z]| | ]|];try (apply N.le_0_l). apply span.
Qed.
Lemma stop_ok h s a p e : facts h s ->
 stop_at h a p e 0<=end_index a p e s 0 /\ end_index a p e s last <= stop_at h a p e last.
Proof.
 intros A. unfold stop_at,end_index. destruct (fixed p e);[|split;reflexivity].
 destruct (known h e) eqn:E.
 - rewrite (known_ok _ _ _ A _ E);split;reflexivity.
 - destruct (eval s e) as [[[z]| | ]|];split;try apply N.le_0_l;try reflexivity;apply span.
Qed.
Lemma reserve_ok h c p s : facts h s -> credit c p s <= reserve h c p.
Proof.
 intros H;destruct c as [a x e|a x e];cbn [credit reserve];
 pose proof (start_ok _ _ a x H);pose proof (stop_ok _ _ a p e H);lia.
Qed.
Theorem priced_loop h e p c b : plan e p=Some c -> bound p b ->
 under (facts h) (While e p) (reserve h c p*(1+b)).
Proof.
 intros C B s H A.
 assert (P : pays e p proper (fun t=>credit c p t*(1+b))).
 { intros t I G r u E. destruct (certified _ _ _ C t G) as [L D].
   specialize (B (dec_clock t) I). rewrite E in B. cbn [snd clock dec_clock set_clock] in B.
   split;[nia|]. intro K. split;[exact (proper_end _ _ _ _ E I)|].
   specialize (D r u E K);nia. }
 eapply N.le_trans;[exact (loop_budget _ _ _ _ P _ H)|].
 apply N.add_le_mono_r,N.mul_le_mono_r,reserve_ok,A.
Qed.
