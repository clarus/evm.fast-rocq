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
From Candidate.Round Require Import Mapped Charge Progress Affine Access WordData Under Progressive Cyclic.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Definition small x b s := exists w,has x w s /\ w2n w<=b.
Definition tracked x y b s := small x b s /\ small y b s.
Lemma fresh x y z b s : y<>x -> small x b s -> small x b (set_var y z s).
Proof.
 intros D (w&H&L);exists w;split;[apply fresh_scope;assumption|assumption].
Qed.
Lemma known x i b s : i<=b -> b<2^64 -> small x b (set_var x (V (W i)) s).
Proof. intros H L;exists (W i);split;[apply local|rewrite natural by lia;exact H]. Qed.
Lemma keep x b s r t p : motion unitUp x p=Some false -> small x b s ->
 evaluate (p,s)=(r,t) -> stays r -> small x b t.
Proof.
 intros M (w&H&L) E R. assert (K:Motion.returns r) by (destruct r as [[]|];try contradiction;exact I).
 exists w;split;[exact (proj2 (MotionProof.sound _ _ _ _ M w _ _ _ H E K))|assumption].
Qed.
Lemma signed_index w : w2n (w:word 64)<2^63 ->
 ReachGuard.index true w=w2n w+2^63.
Proof.
 intros A. unfold ReachGuard.index. change (2^63) with 9223372036854775808 in A |- *.
 rewrite (proj2 (N.leb_gt _ _) A);reflexivity.
Qed.
Lemma enabled_lt x y b s : b<2^63 -> tracked x y b s -> enabled (Cmp Less (ref x) (ref y)) s ->
 number x s<b.
Proof.
 intros B [(w&M&L) (z&U&H)] G.
 destruct (ReachGuard.test true _ _ _ G) as (a&c&A&C&K).
 change (has x a s) in A. change (has y c s) in C.
 unfold has in M,A,U,C. rewrite M in A;rewrite U in C;injection A as A;injection C as C;subst.
 rewrite !signed_index in K by lia. rewrite (numeric _ _ _ M);lia.
Qed.
Theorem limited x y b p a : b<2^63 -> motion unitUp x p=Some true -> motion unitUp y p=Some false ->
 bound p a ->
 under (tracked x y b) (While (Cmp Less (ref x) (ref y)) p) (b*(1+a)).
Proof.
 intros B M J A. apply (rank_under _ _ _ (fun s=>b-number x s));[intros;lia| | |exact A].
 - intros s T G. pose proof (enabled_lt x y b s B T G);lia.
 - intros s r t T G E R. pose proof (enabled_lt x y b s B T G) as L.
   destruct T as [(w&W&U) H]. assert (K:Motion.returns r) by (destruct r as [[]|];try contradiction;exact I).
   pose proof (proj2 (MotionProof.sound _ _ _ _ M w (dec_clock s) _ _ W E K)) as P.
   rewrite (numeric _ _ _ W) in L. cbn [change_word unitUp] in P.
   assert (D:w2n (word_add w (n2w 1))=w2n w+1).
   { exact (small_add w 1 ltac:(lia)). }
   split.
   + split;[exists (word_add w (n2w 1));split;[exact P|lia]|exact (keep _ _ (dec_clock s) _ _ _ J H E R)].
   + rewrite (numeric _ _ _ P),(numeric _ _ _ W);lia.
Qed.
Lemma gate x b f z p a : b<2^64 -> under (small x b) p a ->
 bound (Seq (If (Cmp Lower (lit b) (ref x)) (Raise f z) Skip) p) a.
Proof.
 intros L A s C.
 rewrite evaluate_unfold;cbn [evaluate_body]. rewrite fix_clock_evaluate. rewrite evaluate_unfold.
 cbn [evaluate_body eval ref lit ValWord]. destruct (FLOOKUP (locals s) x) as [[[w]| | ]|] eqn:E;
   try (cbn [snd];lia). cbn [word_cmp ValWord]. rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact L.
 destruct (b<?w2n w) eqn:B.
 - change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true. cbn beta iota.
   rewrite evaluate_unfold;cbn [evaluate_body]. destruct (FLOOKUP (eshapes s) f);[|cbn [snd];lia].
   destruct (eval s z);[|cbn [snd];lia]. destruct (_ && _)%bool;cbn [snd clock empty_locals set_locals];lia.
 - change (negb (bool_decide ((n2w 0:word 64)=n2w 0))) with false. cbn beta iota.
   rewrite evaluate_unfold;cbn [evaluate_body]. apply A;[assumption|exists w;split;[exact E|apply N.ltb_ge;assumption]].
Qed.
