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
From Candidate.Round Require Import Mapped Progress Affine Access PairInput Requirement BlockCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Definition blk := strlit "blk".
Definition mandatory p :=
 forall s w r t, proper s -> has ix (n2w 0) s -> has blk w s ->
 evaluate (p,s)=(r,t) -> r<>Some panSem.Error -> r<>Some panSem.TimeOut -> mapped w.
Lemma op_second op a e es x : needs e x -> needs (Op op (a::e::es)) x.
Proof.
 intros A s H v E. cbn [eval OPT_MMAP] in E.
 destruct (eval s a);[|discriminate E]. destruct (eval s e) eqn:G;[exact (A _ H _ G)|discriminate E].
Qed.
Lemma store_uses a b e :
 needs b (Op Add [ref blk;e]) ->
 (forall s, has ix (n2w 0) s -> eval s e=Some (valN 0)) ->
 mandatory (Store a b).
Proof.
 intros D Z s w r t P I W E K _.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s a) as [[[x]| | ]|];try (injection E as R T;subst;contradiction).
 destruct (eval s b) as [v|] eqn:A;[|injection E as R T;subst;contradiction].
 destruct (D _ P _ A) as (u&B&M). apply sum_eval in B as (c&d&C&H&->).
 change (eval s (ref blk)=Some (ValWord w)) in W. rewrite W in C. rewrite (Z _ I) in H.
 injection C as C;injection H as H;subst. rewrite (proj1 WORD_ADD_0) in M. exact M.
Qed.
Lemma mandatory_seq p q : mandatory p -> mandatory (Seq p q).
Proof.
 intros A s w r t P I W E K Z. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. destruct (evaluate (p,s)) as [[v|] u] eqn:G.
 - injection E as R T;subst. exact (A _ _ _ _ P I W G K Z).
 - eapply A;try eassumption;discriminate.
Qed.
Lemma mandatory_if e p q : mandatory p -> mandatory q -> mandatory (If e p q).
Proof.
 intros A B s w r t P I W E K Z. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[v]| | ]|];try (injection E as R T;subst;contradiction).
 destruct (negb _);[exact (A _ _ _ _ P I W E K Z)|exact (B _ _ _ _ P I W E K Z)].
Qed.
Lemma mandatory_while k p : word_lt (n2w 0:word 64) (n2w k)=true -> mandatory p ->
 mandatory (While (Cmp Less (ref ix) (lit k)) p).
Proof.
 intros L A s w r t P I W E K Z. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold has in I. cbn [eval ref lit] in E. rewrite I in E.
 cbn [word_cmp ValWord] in E. rewrite L in E. change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true in E. cbn beta iota in E.
 destruct (clock s=?0);[injection E as R T;subst;contradiction|].
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [u z] eqn:G.
 refine (A (dec_clock s) w _ _ P I W G _ _);intro U;subst u;injection E as D T;subst;contradiction.
Qed.
Lemma mandatory_first p :
 mandatory p -> requires blk mapped (Dec ix One (lit 0) p).
Proof.
 intros A s w v t P W E. rewrite evaluate_unfold in E;cbn [evaluate_body eval lit] in E.
 destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r u] eqn:G. injection E as V T;subst r.
 refine (A (set_var ix (valN 0) s) _ _ _ P (update_self _ _ _) (fresh_scope _ _ _ _ _ _ W) G _ _);discriminate.
Qed.
Theorem keccak : requires blk mapped (routine guestFn_keccak_absorb_block).
Proof.
 apply mandatory_first,mandatory_seq,mandatory_if; apply mandatory_while;try reflexivity;
 apply mandatory_seq; eapply store_uses;
 first [apply op_second,word_read|apply op_second,op_head,byte_read|intros;assumption].
Qed.
Theorem ripemd : requires blk mapped (routine guestFn_ripemd160_block).
Proof.
 apply mandatory_first,mandatory_seq,mandatory_while; [reflexivity|].
 apply mandatory_seq; eapply store_uses.
 - apply op_head,byte_read.
 - intros s I. unfold has,ix in I;cbn [eval ref OPT_MMAP];rewrite I;reflexivity.
Qed.
Theorem sha : requires blk mapped (routine guestFn_sha256_block).
Proof.
 intros s w v t P W E.
 assert (A : reads s (ref blk)).
 { eapply first_decl; [|exact P|exact E]. apply op_head,shift_head,zero_add. }
 destruct A as (x&H&M). change (has blk x s) in H. unfold has in H,W. rewrite W in H. injection H as H;subst;exact M.
Qed.
