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
From Candidate.Round Require Import Mapped.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Definition rank e p (R: state 64 HostMemory -> N) n :=
 (forall s, proper s -> R s <= n) /\
 (forall s, proper s -> enabled e s -> 0 < R s /\
   forall r u, evaluate (p,dec_clock s)=(r,u) -> stays r -> R u < R s).
Theorem repeat_cost e p R n b : rank e p R n -> bound p b ->
 bound (While e p) (n*(1+b)).
Proof.
 intros [M D] B s H.
 assert (P : pays e p proper (fun t=>R t*(1+b))).
 { intros t I G r u E. destruct (D t I G) as [L A].
   specialize (B (dec_clock t) I). rewrite E in B. cbn [snd clock dec_clock set_clock] in B.
   split;[nia|]. intro K. split;[exact (proper_end _ _ _ _ E I)|].
   specialize (A r u E K);nia. }
 eapply N.le_trans;[exact (loop_budget _ _ _ _ P _ H)|].
 apply N.add_le_mono_r,N.mul_le_mono_r,M,H.
Qed.
Lemma ordinary_loop e p c b : plan e p=Some c -> bound p b ->
 bound (While e p) (last*(1+b)).
Proof.
 intros C. apply (repeat_cost _ _ (credit c p)). split.
 - intros;apply credit_cap.
 - intros s _ E. exact (certified e p c C s E).
Qed.
Definition room a d := (hi + d - 1 - N.max lo a)/d.
Definition slots d := 1+room lo d.
Lemma room_cap a d : 0<d -> 1+room a d <= slots d.
Proof.
 intros H. unfold room,slots,room. rewrite N.max_id. apply N.add_le_mono_l,N.div_le_mono;lia.
Qed.
Lemma room_drop a d : lo<=a<hi -> 0<d -> room (a+d) d < room a d.
Proof.
 intros H P. unfold room. rewrite !N.max_r by lia.
 destruct (N.le_gt_cases hi (a+d)) as [L|L].
 - rewrite N.div_small by lia. apply N.div_str_pos;lia.
 - replace (hi+d-1-a) with (1*d+(hi+d-1-(a+d))) by lia.
   rewrite N.div_add_l by lia. lia.
Qed.
Definition walk e p (next:state 64 HostMemory -> N) d :=
 forall s, proper s -> enabled e s -> forall r u,
 evaluate (p,dec_clock s)=(r,u) -> stays r ->
 lo<=next s<hi /\ next u=next s+d.
Lemma walked e p addr d b : 0<d -> walk e p addr d -> bound p b ->
 bound (While e p) (slots d*(1+b)).
Proof.
 intros P W. apply (repeat_cost _ _ (fun s=>1+room (addr s) d)). split.
 - intros. apply room_cap,P.
 - intros s H E. split;[lia|]. intros r u A K. destruct (W _ H E _ _ A K) as [L B].
   rewrite B. apply N.add_lt_mono_l,room_drop;assumption.
Qed.
Example rooms : slots 1=31104957929 /\ slots 8=3888119742 /\ slots 32=972029937.
Proof. repeat split;reflexivity. Qed.
