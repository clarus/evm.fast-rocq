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
From Candidate.Round Require Import Mapped Charge Meter.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy).
Lemma lookup D f b s args p loc ret r u :
 child D f b -> proper s -> lookup_code (code s) f args=Some (p,(loc,ret)) ->
 evaluate (p,entry s loc)=(r,u) -> r<>Some panSem.TimeOut ->
 clock s<=1+b+calls D f p (entry s loc)+clock u.
Proof.
 intros A C L G R. rewrite (proj1 C) in L.
 specialize (A _ _ _ _ L (entry s loc) r u C G R).
 change (clock s-1 <= b+calls D f p (entry s loc)+clock u) in A. lia.
Qed.
Lemma after D f b x sh xs q c : child D f b -> cost D q c ->
 cost D (DecCall x sh f xs q) (1+b+c).
Proof.
 intros A B s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E. cbn [inspect].
 destruct (OPT_MMAP _ _) as [args|];[|injection E as U V;subst;lia].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:L;[|injection E as U V;subst;lia].
 destruct (clock s=?0);[injection E as U V;subst;contradiction|].
 rewrite fix_clock_evaluate in E. fold (entry s loc) in E.
 destruct (evaluate (p,entry s loc)) as [z u] eqn:G.
 assert (K:z<>Some panSem.TimeOut) by (intro H;subst z;injection E as Y V;subst;contradiction).
 pose proof (lookup _ _ _ _ _ _ _ _ _ _ A C L G K) as T.
 destruct z as [[| | | |v| | ]|];try (injection E as U V;subst;cbn [clock empty_locals set_locals];lia).
 destruct (_ && _)%bool;[|injection E as U V;subst;lia].
 fold (later s x v u) in E.
 destruct (evaluate (q,later s x v u)) as [z h] eqn:J. injection E as U V;subst r t.
 specialize (B (later s x v u) _ _ (proper_end _ _ _ _ G C) J R).
 change (clock u<=c+inspect D q (later s x v u)+clock h) in B.
 cbn [clock set_locals];lia.
Qed.
Definition no_handler (k:option (option (varkind*varname) * option (decname*(varname*prog 64)))) :=
 match k with Some (_,Some _) => False | _ => True end.
Lemma direct D f b k xs : child D f b -> no_handler k ->
 cost D (Call k f xs) (1+b).
Proof.
 intros A H s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E. cbn [inspect]. unfold probe.
 destruct (OPT_MMAP _ _) as [args|];[|injection E as U V;subst;lia].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:L;[|injection E as U V;subst;lia].
 destruct (clock s=?0);[injection E as U V;subst;contradiction|].
 rewrite fix_clock_evaluate in E. fold (entry s loc) in E.
 destruct (evaluate (p,entry s loc)) as [z u] eqn:G.
 assert (K:z<>Some panSem.TimeOut) by (intro J;subst z;injection E as Y V;subst;contradiction).
 pose proof (lookup _ _ _ _ _ _ _ _ _ _ A C L G K) as T.
 destruct k as [[vk [[id [y q]]|]]|];try contradiction;
 destruct z as [[| | | |v| | ]|];
 repeat match type of E with context[match ?j with _ => _ end]=>destruct j end;
 injection E as U V;subst;
 cbn [clock set_locals empty_locals set_kvar set_var set_global set_globals];try rewrite kvar_clock;
 cbn [clock set_locals];lia.
Qed.
Lemma caught D f b vk id x xs q c : child D f b -> bound q c ->
 cost D (Call (Some (vk,Some (id,(x,q)))) f xs) (1+b+c).
Proof.
 intros A H s r t C E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E. cbn [inspect]. unfold probe.
 destruct (OPT_MMAP _ _) as [args|];[|injection E as U V;subst;lia].
 destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:L;[|injection E as U V;subst;lia].
 destruct (clock s=?0);[injection E as U V;subst;contradiction|].
 rewrite fix_clock_evaluate in E. fold (entry s loc) in E.
 destruct (evaluate (p,entry s loc)) as [z u] eqn:G.
 assert (K:z<>Some panSem.TimeOut) by (intro J;subst z;injection E as Y V;subst;contradiction).
 pose proof (lookup _ _ _ _ _ _ _ _ _ _ A C L G K) as T.
 pose proof (proper_end _ _ _ _ G C) as P.
 destruct z as [[| | | |v|e v| ]|];try (injection E as U V;subst;cbn [clock empty_locals set_locals];lia).
 - destruct vk as [[kind y]|];destruct (negb _);try destruct (is_valid_value _ _ _ _);
   injection E as U V;subst;try rewrite kvar_clock;cbn [clock empty_locals set_locals];lia.
 - destruct (bool_decide _);[|injection E as U V;subst;cbn [clock empty_locals set_locals];lia].
   destruct (FLOOKUP _ _);[|injection E as U V;subst;lia].
   destruct (_ && _)%bool;[|injection E as U V;subst;lia].
   specialize (H (later s x v u) P). fold (later s x v u) in E. rewrite E in H.
   cbn [clock later set_var set_locals snd] in H;lia.
Qed.
