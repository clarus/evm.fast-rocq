From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import MotionProof BufferCost DynCost InferPrice PhaseTable ParseCost.
From Candidate Require Import LogicShell KeccakInit.
Definition remainder := strlit "rem".
Definition keccak := strlit "keccak256".
Example hash_code : FLOOKUP installed keccak = binding guestFn_keccak256.
Proof. exact (eq_refl (binding guestFn_keccak256) <: FLOOKUP installed keccak = binding guestFn_keccak256). Qed.
Local Opaque installed.
Section Price.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Definition holds x n p b :=
 forall s w, code s=installed -> has x w s -> w2n w<=n ->
 clock s<=b+clock (snd (evaluate (p,s))).
Lemma skip_before x n p q a b :
 @Cost F installed p a -> @keeps F x p -> holds x n q b ->
 holds x n (Seq p q) (a+b).
Proof.
 intros A B C s w H V L. rewrite evaluate_unfold;cbn [evaluate_body].
 rewrite fix_clock_evaluate. specialize (A _ H). destruct (evaluate (p,s)) as [[r|] u] eqn:E.
 - cbn [snd] in *;lia.
 - specialize (B _ _ _ E I). unfold same in B.
   assert (J : has x w u) by (unfold has;rewrite B;exact V).
   specialize (C _ _ (same_code _ _ _ _ _ E H) J L). cbn [snd] in A;lia.
Qed.
Lemma skip_after x n p q a b :
 holds x n p a -> @Cost F installed q b -> holds x n (Seq p q) (a+b).
Proof.
 intros A B s w H V L. rewrite evaluate_unfold;cbn [evaluate_body].
 rewrite fix_clock_evaluate. specialize (A _ _ H V L). destruct (evaluate (p,s)) as [[r|] u] eqn:E.
 - cbn [snd] in *;lia.
 - specialize (B _ (same_code _ _ _ _ _ E H)). cbn [snd] in A;lia.
Qed.
Lemma copy_at x e d n w s :
 w2n w<=n -> n+32<2^64 -> has x w s -> code s=installed ->
 clock s<=1+n+clock (snd (evaluate (Call (Some (None,None)) (strlit "memcpy") [e;d;Var Local x],s))).
Proof.
 intros L B H C. unfold has in H.
 rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (OPT_MMAP _ _) as [args|] eqn:Q;[|cbn [snd];lia].
 rewrite C. destruct (lookup_code installed _ args) as [[q [lc ret]]|] eqn:K;[|cbn [snd];lia].
 cbn [OPT_MMAP] in Q. cbn [eval] in Q. rewrite H in Q.
 destruct (eval s e),(eval s d);try discriminate Q. injection Q as Q;subst args.
 destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
 unfold lookup_code in K. rewrite copy_binding in K. cbn [binding guestFn_memcpy] in K.
 destruct (_ && _)%bool in K;[|discriminate K]. injection K as A J R;subst q lc ret.
 rewrite fix_clock_evaluate.
 match goal with |- context[evaluate (?p,?v)] =>
   assert (X : FLOOKUP (locals v) lim=Some (ValWord (n2w (w2n w)))) by (rewrite n2w_w2n;reflexivity);
   pose proof (@copy_linear F v (w2n w) X ltac:(lia)) as G;
   change p with (routine guestFn_memcpy);destruct (evaluate (routine guestFn_memcpy,v)) as [[res|] u]
 end; [destruct res|];cbn [snd clock dec_clock set_clock set_locals empty_locals] in *;try lia.
 destruct (negb _);cbn [snd clock set_locals];lia.
Qed.
Lemma copy_var n x e d : n+32<2^64 ->
 holds x n (Call (Some (None,None)) (strlit "memcpy") [e;d;Var Local x]) (1+n).
Proof. intros B s w C H L. exact (copy_at _ _ _ _ _ _ L B H C). Qed.
Definition left_bytes : exp 64 := Op Sub [Var Local lim;Var Local ix].
Lemma no_chunk n p q b : n < 136 ->
 holds remainder n q b ->
 @Under F lim n installed (Dec ix One (panLang.Const (n2w 0))
   (Seq (While (chunk 136) p) (Dec remainder One left_bytes q))) b.
Proof.
 intros T A s C N. rewrite evaluate_unfold;cbn [evaluate_body eval].
 destruct (bool_decide _);[|cbn [snd];lia].
 set (v:=set_locals (FUPDATE (locals s) (ix,ValWord (n2w 0))) s).
 rewrite evaluate_unfold. cbn [evaluate_body]. rewrite fix_clock_evaluate,evaluate_unfold.
 cbn [evaluate_body]. fold v.
 unfold number in N. destruct (FLOOKUP (locals s) lim) as [[[w]| | ]|] eqn:K.
 - assert (G : eval v (chunk 136)=Some (ValWord (n2w 0))).
   { cbn [chunk inc eval OPT_MMAP v set_locals locals].
     rewrite !FLOOKUP_UPDATE. destruct (decide (ix=lim));[discriminate|].
     destruct (decide (ix=ix));[|contradiction]. rewrite K.
     change (Some (ValWord (if negb (word_lo w (n2w 136)) then n2w 1 else n2w 0))=
       Some (@ValWord 64 (n2w 0))).
     rewrite word_lo_w2n. change (w2n (n2w 136:word 64)) with 136.
     rewrite (proj2 (N.ltb_lt _ _) (N.le_lt_trans _ _ _ N T));reflexivity. }
   rewrite G. cbn [ValWord]. change (negb (bool_decide ((n2w 0:word 64)=n2w 0))) with false.
   cbn beta iota. rewrite evaluate_unfold. cbn [evaluate_body].
   assert (D : eval v left_bytes=Some (ValWord (word_sub w (n2w 0)))).
   { cbn [left_bytes eval OPT_MMAP v set_locals locals]. rewrite !FLOOKUP_UPDATE.
     destruct (decide (ix=lim));[discriminate|]. destruct (decide (ix=ix));[|contradiction].
     rewrite K;reflexivity. }
   rewrite D. destruct (bool_decide _);[|cbn [snd v clock set_locals];lia].
   match goal with |- context[evaluate (q,?z)] =>
     assert (R : has remainder (word_sub w (n2w 0)) z) by reflexivity;
     assert (Y : w2n (word_sub w (n2w 0))<=n) by
       (rewrite word_sub_w2n;[change (w2n (n2w 0:word 64)) with 0;lia|
       rewrite word_ls_w2n;apply N.leb_le;change (w2n (n2w 0:word 64)) with 0;lia]);
     specialize (A z _ C R Y);destruct (evaluate (q,z))
   end. exact A.
 - cbn [chunk eval v set_locals locals]; rewrite FLOOKUP_UPDATE; destruct (decide (ix=lim));[discriminate|rewrite K;cbn [snd clock set_locals ValWord];unfold v;cbn [clock set_locals];lia].
 - cbn [chunk eval v set_locals locals]; rewrite FLOOKUP_UPDATE; destruct (decide (ix=lim));[discriminate|rewrite K;cbn [snd clock set_locals ValWord];unfold v;cbn [clock set_locals];lia].
 - cbn [chunk eval v set_locals locals]; rewrite FLOOKUP_UPDATE; destruct (decide (ix=lim));[discriminate|rewrite K;cbn [snd clock set_locals ValWord];unfold v;cbn [clock set_locals];lia].
Qed.
End Price.
