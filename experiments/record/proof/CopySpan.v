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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Buffers.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import InputGuard Propagate.
Definition dst := strlit "dst".
Definition point := Op Add [Var Local dst;Var Local ix] : exp 64.
Lemma chunk_true s i n k : pos s i n -> i+k<=n -> n<2^64 ->
 eval s (chunk k)=Some (ValWord (n2w 1)).
Proof.
 intros P A B. unfold chunk.
 change (match eval s (Var Local lim), eval s (inc k) with
    | Some (Val (Word x)),Some (Val (Word y)) =>
      Some (@ValWord 64 (if word_cmp NotLower x y then n2w 1 else n2w 0))
    | _,_ => None end = Some (ValWord (n2w 1))).
 rewrite (eval_inc _ _ _ k P). cbn [eval word_cmp];rewrite (proj2 P).
 cbn [ValWord]. rewrite word_lo_w2n,!w2n_n2w.
 change (dimword 64) with (2^64). rewrite !N.mod_small by lia.
 rewrite (proj2 (N.ltb_ge _ _) A). reflexivity.
Qed.
Lemma pop k p s t i n : @storeStep HostMemory k p -> pos s i n ->
 i+k<=n -> n<2^64 -> evaluate (While (chunk k) p,s)=(None,t) ->
 exists u, evaluate (p,dec_clock s)=(None,u) /\ pos u (i+k) n /\
   clock s=1+clock u /\ evaluate (While (chunk k) p,u)=(None,t).
Proof.
 intros B P L H E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite (chunk_true _ _ _ _ P L H) in E.
 change (negb (bool_decide (n2w 1=n2w 0:>word 64))) with true in E.
 cbn beta iota in E. destruct (clock s=?0) eqn:Z;[discriminate E|].
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,dec_clock s)) as [r u] eqn:Q.
 destruct (B (dec_clock s) i n r u P Q) as (C&NC&NB&A).
 destruct r as [[]|];try contradiction;try discriminate E.
 exists u. split;[reflexivity|]. split;[exact (A eq_refl)|].
 split;[apply N.eqb_neq in Z;cbn [dec_clock clock set_clock] in C;lia|exact E].
Qed.
Lemma minimum k p n : @storeStep HostMemory k p -> n<2^64 ->
 forall z s t i, pos s i n -> i+z*k<=n ->
 evaluate (While (chunk k) p,s)=(None,t) -> z+clock t<=clock s.
Proof.
 intros B H. induction z as [|z IH] using N.peano_ind.
 - intros s t i P L E. exact (evaluate_clock _ _ _ _ E).
 - intros s t i P L E. rewrite N.mul_succ_l in L.
   destruct (pop _ _ _ _ _ _ B P ltac:(lia) H E) as (u&_&G&C&Q).
   specialize (IH u t (i+k) G ltac:(lia) Q). lia.
Qed.
Lemma written k p n s t : @storeStep HostMemory k p ->
 touch p point -> motion unitUp dst p=Some false -> motion (Plus (n2w k)) ix p=Some true ->
 charge emptyTable p=Some 0 ->
 k<=hi -> proper s -> pos s 0 n -> 0<k<=n -> n<2^64 ->
 evaluate (While (chunk k) p,s)=(None,t) ->
 reads s (Var Local dst) /\ n/k<=slots k.
Proof.
 intros B R X Y Z K C P [D L] H E.
 specialize (minimum _ _ _ B H (n/k) s t 0 P ltac:(pose proof (N.div_mod n k ltac:(lia));nia) E) as A.
 pose proof (Buffers.run (chunk k) _ _ _ (conj D K) R X Y Z s C) as U.
 rewrite E in U;cbn [snd] in U. split;[|lia].
 destruct (pop _ _ _ _ _ _ B P L H E) as (u&Q&_).
 destruct (R (dec_clock s) C _ _ Q I) as (w&W&M).
 apply sum_eval in W as (a&b&V&T&->).
 pose proof (proj1 P) as F. change (eval (dec_clock s) (Var Local ix)=Some (ValWord (n2w 0))) in F.
 rewrite F in T;injection T as T;subst b. rewrite (proj1 WORD_ADD_0) in M.
 exists a;split;[exact V|exact M].
Qed.
