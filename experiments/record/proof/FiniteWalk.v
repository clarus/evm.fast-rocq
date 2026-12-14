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
From Candidate.Round Require Import Mapped Meter Progress.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FunSize Numbered.
From Stdlib Require Import List.
Section Path.
Context (e:exp 64) (body:prog 64).
Definition turn s t := enabled e s /\ exists r,evaluate (body,dec_clock s)=(r,t) /\ stays r.
Definition done s := fst (evaluate (While e body,s))<>Some panSem.TimeOut.
Inductive moves : VM -> nat -> Prop :=
| stop s : done s -> (forall t,~turn s t) -> moves s O
| take s t n : done s -> turn s t -> moves t n -> moves s (S n).
Lemma unique s t u : turn s t -> turn s u -> t=u.
Proof.
 intros [_ [r [E _]]] [_ [z [G _]]]. rewrite E in G;inversion G;reflexivity.
Qed.
Lemma finished s n : moves s n -> done s.
Proof. intros H;destruct H;assumption. Qed.
Lemma absence s : ~enabled e s -> forall t,~turn s t.
Proof. intros H t [E _];exact (H E). Qed.
Lemma ending s r t : evaluate (body,dec_clock s)=(r,t) -> ~stays r -> forall u,~turn s u.
Proof.
 intros E H u [_ [z [G A]]]. rewrite E in G;injection G as R _;subst;contradiction.
Qed.
Theorem account b (B:Meter.finite body b) s r t :
 proper s -> evaluate (While e body,s)=(r,t) -> r<>Some panSem.TimeOut ->
 exists n,moves s n /\ clock s <= (1+N.of_nat n)*(1+b)+clock t.
Proof.
 remember (clock s) as k eqn:K. revert s K.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s K H E X. assert (D:done s) by (unfold done;rewrite E;exact X).
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:A;
  try (injection E as _ U;subst t;exists O;split;[apply stop;[exact D|apply absence;intros (v&M&_);rewrite A in M;discriminate M]|lia]).
 destruct (negb _) eqn:T; [|injection E as _ U;subst t;exists O;split;
  [apply stop;[exact D|apply absence;intros (v&M&Y&_);rewrite A in M;injection M as F;subst;congruence]|lia]].
 destruct (clock s =? 0) eqn:Z; [injection E as U _;subst r;contradiction|].
 assert (G:enabled e s) by (exists w;auto).
 rewrite fix_clock_evaluate in E. destruct (evaluate (body,dec_clock s)) as [z u] eqn:P.
 pose proof (evaluate_clock _ _ _ _ P) as L. cbn [clock dec_clock set_clock] in L.
 apply N.eqb_neq in Z.
 assert (W: z<>Some panSem.TimeOut).
 { intros Q;subst z;injection E as F _;subst;contradiction. }
 specialize (B (dec_clock s) _ _ H P W). unfold none in B; cbn [clock dec_clock set_clock] in B.
 destruct z as [res|]; [destruct res|];
  try (injection E as _ U;subst t;exists O;split;[apply stop;[exact D|eapply ending;[exact P|cbn [stays];tauto]]|cbn [N.of_nat];nia]);
 destruct (IH (clock u) ltac:(lia) u eq_refl (proper_end _ _ _ _ P H) E X) as [n [M R]];
 exists (S n);(split;[eapply take;[exact D|split;[exact G|eexists;split;[exact P|exact I]]|exact M]|rewrite Nat2N.inj_succ;nia]).
Qed.
End Path.
