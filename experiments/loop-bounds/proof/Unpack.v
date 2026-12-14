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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped.
From Candidate.VisitBounds Require Import Completion.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Lemma finished v : good (Some (panSem.Return v)).
Proof. split;discriminate. Qed.
Lemma brk : good (Some panSem.Break).
Proof. split;discriminate. Qed.
Lemma separate p q s r t : run (Seq p q) s r t ->
  (r<>None /\ run p s r t) \/ exists u,run p s None u /\ run q u r t.
Proof.
 intros [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[v|] u] eqn:G.
 - injection E as U V;subst;left;split;[discriminate|split;assumption].
 - right;exists u;split;split;try assumption;apply normal.
Qed.
Lemma scope x sh e p s r t : run (Dec x sh e p) s r t ->
 exists v u,eval s e=Some v /\ shape_of v=sh /\
 run p (set_var x v s) r u /\ t=restore x s u.
Proof.
 intros [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|] eqn:F;[|reject E].
 destruct (bool_decide _) eqn:T;[|reject E]. apply bool_decide_spec in T.
 destruct (evaluate (p,_)) as [z u] eqn:G. injection E as Z U;subst z t.
 exists v,u;split;[reflexivity|]. split;[auto|]. split;[split;assumption|reflexivity].
Qed.
Lemma setting x e s r t : run (Assign Local x e) s r t ->
 exists v,eval s e=Some v /\ r=None /\ t=set_var x v s.
Proof.
 intros [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|reject E].
 destruct (is_valid_value _ _ _ _);[|reject E]. injection E as R T;subst;exists v;auto.
Qed.
Lemma leave e s r t : run (panLang.Return e) s r t ->
 exists v,eval s e=Some v /\ r=Some (panSem.Return v) /\ t=empty_locals s.
Proof.
 intros [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [v|];[|reject E].
 destruct (_<=?32);[|reject E]. injection E as R T;subst;exists v;auto.
Qed.
Lemma choice e k p q s r t : Contract.test s e k ->
 run (If e p q) s r t -> if k then run p s r t else run q s r t.
Proof.
 intros A [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold Contract.test in A. rewrite A in E. destruct k;split;assumption.
Qed.
Definition called r := match r with
 | Some (panSem.Return _) | Some (Exception _ _) | Some (FinalFFI _)=>True
 | _=>False end.
Definition from s f (args:list (v 64)) r u :=
 exists p loc ret, lookup_code installed f args=Some (p,(loc,ret)) /\
 run p (entry s loc) r u /\ called r.
Definition actual s f xs r u := exists args,OPT_MMAP (eval s) xs=Some args /\ from s f args r u.
Lemma from_end s f args r u : proper s->from s f args r u->proper u.
Proof.
 intros C (p&loc&ret&_&E&_); exact (outcome_ok p (entry s loc) _ _ C E).
Qed.
Lemma arguments s f xs args r t :
 actual s f xs r t -> OPT_MMAP (eval s) xs=Some args -> from s f args r t.
Proof. intros (l&H&E) L. rewrite H in L;injection L as ->;assumption. Qed.

Definition called_post (dest:option (option (varkind*varname))) s v r t u :=
 match dest with
 | None => r=Some (panSem.Return v) /\ t=empty_locals u
 | Some None => r=None /\ t=set_locals (locals s) u
 | Some (Some (k,x)) => r=None /\ t=set_kvar k x v (set_locals (locals s) u)
 end.
Definition syntax (dest:option (option (varkind*varname))) f xs : prog 64 :=
 Call (match dest with None=>None|Some d=>Some (d,None) end) f xs.
Definition sent r := match r with Some (Exception _ _)|Some (FinalFFI _)=>True|_=>False end.
Lemma transmitted r : sent r->called r.
Proof. destruct r as [[]|];simpl;auto. Qed.
Lemma direct dest f xs s r t : proper s -> run (syntax dest f xs) s r t ->
 exists u z, actual s f xs z u /\
  ((exists v,z=Some (panSem.Return v) /\ called_post dest s v r t u) \/
   (sent z /\ r=z /\ t=empty_locals u)).
Proof.
 intros C [E H]. unfold syntax in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:K;[|reject E].
 rewrite (proj1 C) in E. destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:L;[|reject E].
 destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
 fold (entry s loc) in E. destruct (evaluate (p,entry s loc)) as [z u] eqn:G.
 assert (Z:called z).
 { destruct z as [[]|];try exact I;reject E. }
 exists u,z;split.
 { exists args;split;[exact K|]. exists p,loc,ret;split;[exact L|].
   split;[split;[exact G|destruct z as [[]|];try contradiction;split;discriminate]|exact Z]. }
 destruct z as [[| | | |v|id v|ev]|];try contradiction.
 - destruct (negb _);[reject E|]. destruct dest as [[[kind x]|]|];cbn beta iota in E;
    try (destruct (is_valid_value _ _ _ _);[|reject E]);
    injection E as R T;subst r t;left;exists v;repeat split.
 - destruct dest;injection E as R T;subst;right;repeat split.
 - injection E as R T;subst;right;repeat split.
Qed.
Lemma binding_run x sh f xs q s r t : proper s -> run (DecCall x sh f xs q) s r t ->
 exists u z,actual s f xs z u /\
 ((exists v h,z=Some (panSem.Return v) /\ shape_of v=sh /\
 run q (later s x v u) r h /\ t=restore x s h) \/
 (sent z /\ r=z /\ t=empty_locals u)).
Proof.
 intros C [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|] eqn:K;[|reject E].
 rewrite (proj1 C) in E. destruct (lookup_code _ _ _) as [[p [loc ret]]|] eqn:L;[|reject E].
 destruct (clock s=?0);[reject E|]. rewrite fix_clock_evaluate in E.
 fold (entry s loc) in E. destruct (evaluate (p,entry s loc)) as [z u] eqn:G.
 assert (Z:called z).
 { destruct z as [[]|];try exact I;reject E. }
 exists u,z;split.
 { exists args;split;[exact K|]. exists p,loc,ret;split;[exact L|].
   split;[split;[exact G|destruct z as [[]|];try contradiction;split;discriminate]|exact Z]. }
 destruct z as [[| | | |v|id v|ev]|];try contradiction.
 - destruct (_ && _)%bool eqn:B;[|reject E]. apply Bool.andb_true_iff in B as [B _].
   apply bool_decide_spec in B. fold (later s x v u) in E.
   destruct (evaluate (q,_)) as [y h] eqn:F. injection E as R T;subst y t.
   left;exists v,h;split;[reflexivity|]. split;[exact B|]. split;[split;assumption|reflexivity].
 - injection E as R T;subst;right;repeat split.
 - injection E as R T;subst;right;repeat split.
Qed.
