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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Progressive HeaderRange.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition mm := strlit "m".
Definition jj := strlit "j".
Definition segment (m n:word 64) := word_add (word_sub m n) (W 1).
Definition sizes l s := exists m n, has mm m s /\ has lim n s /\
 w2n m<=l /\ w2n n<=l /\ w2n (segment m n)<=l+1.
Lemma fresh_sizes x a l s : x<>mm -> x<>lim -> sizes l s -> sizes l (set_var x a s).
Proof.
 intros M N (m&n&A&B&L). exists m,n. split;[apply fresh_scope;assumption|].
 split;[apply fresh_scope;assumption|exact L].
Qed.
Lemma remains p l s t : motion unitUp mm p=Some false -> motion unitUp lim p=Some false ->
 sizes l s -> evaluate (p,s)=(None,t) -> sizes l t.
Proof.
 intros M N (m&n&A&B&L) E. exists m,n. split;[exact (proj2 (MotionProof.sound _ _ _ _ M _ _ _ _ A E I))|].
 split;[exact (proj2 (MotionProof.sound _ _ _ _ N _ _ _ _ B E I))|exact L].
Qed.
Lemma sized_seq l p q a b :
 motion unitUp mm p=Some false -> motion unitUp lim p=Some false ->
 under (sizes l) p a -> under (sizes l) q b -> under (sizes l) (Seq p q) (a+b).
Proof.
 intros M N A B. eapply sequence;[exact A| |exact B].
 intros s t _ H E;exact (remains _ _ _ _ M N H E).
Qed.
Lemma sized_dec l x sh e p a : x<>mm -> x<>lim ->
 under (sizes l) p a -> under (sizes l) (Dec x sh e p) a.
Proof.
 intros M N A. eapply define_under;[|exact A]. intros s v H E;apply fresh_sizes;assumption.
Qed.
Lemma sized_call l x sh f xs p a b : x<>mm -> x<>lim -> callee f a ->
 under (sizes l) p b -> under (sizes l) (DecCall x sh f xs p) (1+a+b).
Proof.
 intros M N A B. apply scope_under;[exact A| |exact B].
 intros s t v H;apply fresh_sizes;[assumption|assumption|exact H].
Qed.
Lemma small_seq x l p q a b :
 motion unitUp x p=Some false ->
 under (small x l) p a -> under (small x l) q b -> under (small x l) (Seq p q) (a+b).
Proof.
 intros M A B. eapply sequence;[exact A| |exact B].
 intros s t _ H E;exact (HeaderRange.keep _ _ _ _ _ _ M H E I).
Qed.
Lemma small_dec tgt l x sh e p a : x<>tgt ->
 under (small tgt l) p a -> under (small tgt l) (Dec x sh e p) a.
Proof.
 intros M A. eapply define_under;[|exact A]. intros s v H E;apply fresh;assumption.
Qed.
Lemma counted (P:VM->Prop) e p c l b :
 plan e p=Some c -> (forall s,P s->credit c p s<=l) ->
 (forall s, P s -> P (dec_clock s)) ->
 (forall s r t,P s -> enabled e s -> evaluate (p,dec_clock s)=(r,t) -> stays r -> P t) ->
 under P p b -> under P (While e p) (l*(1+b)).
Proof.
 intros A M J T B s C H.
 assert (K:pays e p (fun u=>proper u /\ P u) (fun u=>credit c p u*(1+b))).
 { intros u [U X] G r t E. specialize (B (dec_clock u) U (J u X)).
   rewrite E in B;cbn [clock snd dec_clock set_clock] in B.
   destruct (certified _ _ _ A u G) as [Y Z]. split;[nia|].
   intros R;split;[split;[exact (proper_end _ _ _ _ E U)|exact (T _ _ _ X G E R)]|].
   specialize (Z r t E R);nia. }
 apply (N.le_trans _ _ _ (loop_budget _ _ _ _ K _ (conj C H))).
 apply N.add_le_mono_r,N.mul_le_mono_r,M,H.
Qed.
Lemma rising i n l p b : motion unitUp i p=Some true -> motion unitUp n p=Some false ->
 bound p b -> under (small n l) (While (Cmp Lower (ref i) (ref n)) p) (l*(1+b)).
Proof.
 intros A B K. apply (counted _ _ _ (Rise false i (ref n))).
 - unfold plan,Credits.choose,steps,ref;cbn beta iota. rewrite A;reflexivity.
 - intros s (w&H&L). unfold credit,end_index,fixed,ref;cbn beta iota. rewrite B.
   change (eval s (Var Local n)=Some (ValWord w)) in H. rewrite H.
   change (w2n w - value false i s <= l);lia.
 - intros;assumption.
 - intros s r t X _ E R;exact (HeaderRange.keep _ _ (dec_clock s) _ _ _ B X E R).
 - apply forget;exact K.
Qed.
Definition span l k s := small jj k s /\ small lim l s.
Lemma falling l k p b : motion MinusOne jj p=Some true -> motion unitUp lim p=Some false ->
 under (small lim l) p b ->
 under (span l k) (While (Cmp Lower (lit 0) (ref jj)) p) (k*(1+b)).
Proof.
 intros A B K. apply (counted _ _ _ (Fall false jj (lit 0))).
 - unfold plan,Credits.choose,steps,ref,lit;cbn beta iota. rewrite A;reflexivity.
 - intros s [(w&H&L) _]. cbn [credit]. rewrite (value_has _ _ _ _ H).
   cbn [ReachGuard.index];lia.
 - intros;assumption.
 - intros s r t [(w&H&L) X] G E R.
   pose proof (proj2 (MotionProof.sound _ _ _ _ A _ (dec_clock s) _ _ H E
     ltac:(destruct r as [[]|];try contradiction;exact I))) as Y.
   split;[|exact (HeaderRange.keep _ _ (dec_clock s) _ _ _ B X E R)].
   exists (word_sub w (W 1));split;[exact Y|].
   destruct (ReachGuard.test false _ _ _ G) as (a&z&V&U&D).
   change (has jj z s) in U. unfold has in H,U;rewrite H in U;injection U as U;subst z.
   pose proof (retreat false w ltac:(change (0<w2n w);change (w2n a<w2n w) in D;lia)) as D'.
     change (w2n (word_sub w (W 1))+1=w2n w) in D';lia.
 - intros s C [_ X];exact (K _ C X).
Qed.
