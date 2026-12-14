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
From Candidate.Round Require Import Mapped WordData Contract Invoke ZeroProduct ZeroCalls Carried.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition den := strlit "den".
Definition divisor := strlit "di".
Definition acc := strlit "acc".
Definition nz := strlit "nz".
Definition atom := strlit "p".
Definition loaded s := exists w,contains s den (quad w).
Definition ready s := loaded s /\ has ix (W 0) s.
Definition closed p := forall s t,proper s -> ready s -> evaluate (p,s)=(None,t) -> has nz (W 1) t.
Lemma unchanged p s t : keeps den p -> motion unitUp ix p=Some false ->
 ready s -> evaluate (p,s)=(None,t) -> ready t.
Proof.
 intros M A [[w H] I] E;split;[|exact (shrinks _ _ A _ _ _ I E)].
 exists w;unfold contains. rewrite (M _ _ E);exact H.
Qed.
Lemma join p q s t : evaluate (Seq p q,s)=(None,t) ->
 exists u,evaluate (p,s)=(None,u) /\ evaluate (q,u)=(None,t).
Proof.
 intros E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,s)) as [[v|] u] eqn:G;[discriminate E|exists u;auto].
Qed.
Lemma prefix p q : keeps den p -> motion unitUp ix p=Some false -> closed q -> closed (Seq p q).
Proof.
 intros M A B s t C R E. destruct (join _ _ _ _ E) as [u [F G]].
 exact (B _ _ (proper_end _ _ _ _ F C) (unchanged _ _ _ M A R F) G).
Qed.
Lemma load_fresh x a s : x<>den -> loaded s -> loaded (set_var x a s).
Proof.
 intros H [w D];exists w;unfold contains;rewrite (other _ _ _ _ H);exact D.
Qed.
Lemma bind x sh e p : x<>den -> x<>ix -> x<>nz -> closed p -> closed (Dec x sh e p).
Proof.
 intros A B K H s t C [D N] E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [a|];[|discriminate E]. destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r u] eqn:F. injection E as U V;subst r t.
 apply after_scope;[assumption|].
 apply (H (set_var x a s) u C);[split;[apply load_fresh|apply fresh_scope];assumption|exact F].
Qed.
Lemma receive x sh f xs p : x<>den -> x<>ix -> x<>nz -> closed p -> closed (DecCall x sh f xs p).
Proof.
 intros A B K H s t C [D N] E.
 destruct (action _ _ _ _ _ _ _ E) as (a&u&v&->&_&P&G).
 apply after_scope;[assumption|].
 apply (H (update s x a u) v (P C));[split;[apply load_fresh;[exact A|exact D]|apply fresh_scope;[exact B|exact N]]|exact G].
Qed.
Definition finish p :=
 DecCall divisor components (strlit "u256_from_word") [ref ix]
 (Seq (written divisor (strlit "u256_mul") [ref divisor;ref den])
 (Seq (written acc (strlit "u256_div") [ref atom;ref divisor])
 (Seq p (written nz (strlit "u256_is_zero") [ref acc])))).
Lemma stop p : keeps acc p -> closed (finish p).
Proof.
 intros M s t C [[w D] N] E.
 destruct (action _ _ _ _ _ _ _ E) as (a&u&v&->&F&P&G).
 assert (A:a=zero) by exact (F _ _ (from_word s (ref ix) _ C N)). subst a.
 set (s0:=update s divisor zero u) in *. assert (P0:proper s0) by exact (P C).
 destruct (join _ _ _ _ G) as [s1 [J G1]]. pose proof (proper_end _ _ _ _ J P0) as P1.
 destruct (direct _ _ _ _ _ J) as (a1&u1&U1&F1).
 assert (B:a1=zero).
 { apply (F1 1 (exact_value zero));apply ZeroCalls.mul with (w:=w);[exact P0| |].
   - exact (WordData.local _ _ _) || reflexivity.
   - unfold read;cbn [eval ref]. unfold s0,update.
     rewrite (other den divisor _ _ ltac:(discriminate));exact D. }
 subst a1.
 destruct (join _ _ _ _ G1) as [s2 [K G2]]. pose proof (proper_end _ _ _ _ K P1) as P2.
 destruct (direct _ _ _ _ _ K) as (a2&u2&U2&F2).
 assert (L:a2=zero).
 { apply (F2 1 (exact_value zero));apply ZeroCalls.divide;[exact P1|].
   rewrite U1;reflexivity. }
 subst a2.
 destruct (join _ _ _ _ G2) as [s3 [O G3]]. pose proof (proper_end _ _ _ _ O P2) as P3.
 destruct (direct _ _ _ _ _ G3) as (a3&u3&U3&F3).
 assert (Z:a3=V (W 1)).
 { apply (F3 0 (exact_value (V (W 1))));apply ZeroCalls.is_zero;[exact P3|].
   unfold read;cbn [eval ref];rewrite (M _ _ O),U2;reflexivity. }
 subst a3 v. apply after_scope;[discriminate|apply WordData.local].
Qed.
