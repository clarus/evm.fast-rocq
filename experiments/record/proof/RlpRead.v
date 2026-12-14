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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards WordData BlockCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Definition acc := strlit "v".
Definition go := Cmp Lower (ref ix) (ref lim).
Definition readStep e := Seq (Assign Local acc e)
 (Assign Local ix (Op Add [ref ix;lit 1])).
Definition run s n m t := still s t /\ exists i w, i<=n /\ m=n-i /\
 has acc w t /\ has ix (W i) t /\ has lim (W n) t.
Definition ready_word s t := still s t /\ exists w,has acc w t.
Definition length_result s (a:v 64) t := still s t /\ exists w,a=V w.
Lemma step s n m t op xs (R:Result) : n<=8 -> run s n m t -> enabled go t ->
 0<m /\ cert (dec_clock t) (readStep (Op op xs)) 0 (Iteration.credit (run s n) m) R.
Proof.
 intros U (S&i&w&L&Z&A&I&N) E.
 destruct (ReachGuard.test false _ _ _ E) as (a&b&B&C&J).
 change (has ix a t) in B. change (has lim b t) in C.
 unfold has in B,C. unfold has in I,N. rewrite I in B;rewrite N in C.
 injection B as B;injection C as C;subst a b.
 change (w2n (W i)<w2n (W n)) in J. rewrite !natural in J by lia.
 split;[lia|]. apply assign_checked. intros v H. destruct (operator _ _ _ _ H) as (z&->).
 set (u:=set_var acc (ValWord z) (dec_clock t)).
 assert (K:has ix (W i) u).
 { apply fresh_scope;[discriminate|exact I]. }
 eapply (assign _ _ _ _ (V (W (i+1)))).
 - apply add_n;[exact K|reflexivity].
 - exists (n-(i+1)). split;[lia|]. split;[exact S|].
   exists (i+1),z. split;[lia|]. split;[reflexivity|]. split.
   + change (has acc z (set_var ix (V (W (i+1))) u)).
     apply fresh_scope;[discriminate|apply local].
   + split;[apply local|].
     change (has lim (W n) (set_var ix (V (W (i+1))) u)).
     apply fresh_scope;[discriminate|]. apply fresh_scope;[discriminate|exact N].
Qed.
Lemma loop s n t op xs (R:Result) : n<=8 -> run s n n t ->
 cert t (While go (readStep (Op op xs))) 8 (ready_word s) R.
Proof.
 intros H K. eapply widen.
 - eapply (iterations (run s n) _ _ 0);[|intros;apply step;assumption|exact K].
   intros m u (S&i&w&L&Z&A&I&N) _. split;[assumption|exists w;assumption].
 - lia.
Qed.
Theorem body_price n s : proper s -> n<=8 -> has lim (W n) s ->
 cert s (routine guestFn_rlp_read_length) 9 (fun _=>True) (length_result s).
Proof.
 intros P L N. cbn [routine guestFn_rlp_read_length body].
 apply Guards.ignore;[intros;apply no_rlp;[exact P|lia]|].
 eapply let_in;[reflexivity|]. eapply let_in;[reflexivity|].
 eapply (Contract.seq _ _ _ 8 1 (ready_word s)).
 - apply (loop s n);[assumption|]. split;[split;reflexivity|].
   exists 0,(W 0). split;[lia|]. split;[lia|]. split.
   + apply fresh_scope;[discriminate|apply local].
   + split;[apply local|]. do 2 (apply fresh_scope;[discriminate|]). exact N.
 - intros t (S&w&A). eapply (done _ _ (V w));[exact A|].
   split;[exact S|exists w;reflexivity].
Qed.
Definition name := strlit "rlp_read_length".
Theorem call_price n s e z : proper s -> n<=8 -> gives s z (W n) ->
 target s name [e;z] 9 (length_result s).
Proof.
 intros C U L. apply target_ok;[exact C|].
 intros args p loc ret A G. unfold gives in L.
 cbn [OPT_MMAP] in A. rewrite L in A. destruct (eval s e);[|discriminate A]. injection A as V;subst args.
 unfold lookup_code,name in G;rewrite code_rlp_read_length in G.
 change (binding guestFn_rlp_read_length) with
  (Some ([(strlit "p",One);(lim,One)],(routine guestFn_rlp_read_length,One))) in G.
 cbn beta iota in G. destruct (_ && _)%bool;[|discriminate G].
 injection G as Q T Y;subst. match goal with |- cert ?st _ _ _ _ => exact (body_price n st C U eq_refl) end.
Qed.
