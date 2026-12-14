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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards Affine Access WordData ScratchArena Cyclic SavedLists RecordIO HeaderReturn RlpHeader Walker Descend.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Implicit Types (base adr:word 64).
Definition tag := strlit "h".
Definition field k := RField k (ref tag).
Definition choose :=
 If (Cmp NotEqual (field 2) (lit 0)) descend (Assign Local pos (ref resume)).
Definition finish :=
 Dec payload One (Op Add [ref pos;field 0])
 (Dec resume One (Op Add [ref payload;field 1]) choose).
Definition item :=
 DecCall tag (Comb [One;One;One]) RlpHeader.name [ref pos;Op Sub [ref stop;ref pos]] finish.
Definition step := If (Cmp Equal (ref pos) (ref stop)) pop item.
Lemma introduce base n i e adr d s x v : x<>go -> x<>pos -> x<>stop -> x<>top ->
 frame base n i e adr d s -> frame base n i e adr d (set_var x v s).
Proof.
 intros A B C D (P&L&S&G&I&F&T). split;[exact P|]. split;[assumption|]. split;[exact S|].
 repeat split;apply fresh_scope;assumption.
Qed.
Lemma after_call base n i e adr d s t :
 frame base n i e adr d s -> proper t -> still s t ->
 frame base n i e adr d (set_locals (locals s) t).
Proof.
 intros (P&L&S&G&I&F&T) C H. split;[exact C|]. split;[assumption|].
 split;[exact (preserved _ _ _ _ _ _ _ H S)|]. repeat split;assumption.
Qed.
Lemma fields s h l k : eval s (ref tag)=Some (head3 h l k) ->
 gives s (field 0) (W h) /\ gives s (field 1) (W l) /\ gives s (field 2) (W k).
Proof.
 intros A. unfold gives,field. cbn [eval ref] in A |- *. rewrite A. repeat split;reflexivity.
Qed.
Lemma tag_value s x y : x<>tag -> forall v,eval s (ref tag)=Some v ->
 eval (set_var x y s) (ref tag)=Some v.
Proof.
 intros A v B. cbn [eval ref locals set_var set_locals]. rewrite FLOOKUP_UPDATE.
 destruct (decide _);[contradiction|exact B].
Qed.
Lemma skipped base i e h l k : e<2^64 -> i<=e -> mapped (plus base i) -> sizes (e-i) h l k ->
 i+h+l<=e /\ potential base (i+h+l)<potential base i /\
 (k<>0 -> potential base (i+h)<potential base i).
Proof.
 intros E U M (P&Q&K&D). split;[lia|]. split.
 - apply decreases;[lia|lia|exact M].
 - intros Z;specialize (D Z);apply decreases;[lia|lia|exact M].
Qed.
Theorem select base n i e adr d s h l k (R:Result) :
 frame base n i e adr d s ->
 has payload (plus base (i+h)) s -> has resume (plus base (i+h+l)) s ->
 eval s (ref tag)=Some (head3 h l k) ->
 mapped (plus base i) -> sizes (e-i) h l k -> n<2^64 ->
 cert s choose 2 (advance base n (watch base i d)) R.
Proof.
 intros F J L T M S N.
 pose proof F as (C&I&E&G&U&A&B).
 pose proof (valid_end _ _ _ _ _ _ E) as H.
 destruct (skipped base i e h l k ltac:(lia) I M S) as (P&Q&D).
 destruct (fields _ _ _ _ T) as (_&_&X).
 assert (K:k<2^64) by (unfold sizes in S;lia).
 eapply Contract.choose;[exact (cmpnz _ _ _ X K)| |].
 - intros Z;apply Bool.negb_true_iff,N.eqb_neq in Z.
   apply (push_frame base n adr d i (i+h) (i+h+l) e);[exact F|exact J|exact L|lia|lia|apply D,Z].
 - intros _. apply (jump base n adr d i (i+h+l) e);[exact F|assumption|lia|assumption].
Qed.
Theorem finish_item base n i e adr d s h l k (R:Result) :
 frame base n i e adr d s -> eval s (ref tag)=Some (head3 h l k) ->
 mapped (plus base i) -> sizes (e-i) h l k -> n<2^64 ->
 cert s finish 2 (advance base n (watch base i d)) R.
Proof.
 intros F T M S N. destruct (fields _ _ _ _ T) as (H&L&K).
 eapply (let_in _ _ _ _ (V (plus base (i+h)))).
 - rewrite <- append. apply WordData.add;[exact (proj1 (proj2 (proj2 (proj2 (proj2 F)))))|exact H].
 - apply Walker.after_scope;try discriminate.
   pose proof (tag_value s payload (V (plus base (i+h))) ltac:(discriminate) _ T) as A.
   eapply (let_in _ _ _ _ (V (plus base (i+h+l)))).
   + rewrite <- (append base (i+h) l).
     apply WordData.add;[apply var,local|exact (proj1 (proj2 (fields _ _ _ _ A)))].
   + apply Walker.after_scope;try discriminate.
     apply (select base n i e adr d _ h l k).
     * do 2 (apply introduce;try discriminate);exact F.
     * apply fresh_scope;[discriminate|apply local].
     * apply local.
     * apply tag_value;[discriminate|exact A].
     * exact M.
     * exact S.
     * exact N.
Qed.
Theorem read_item base n i e adr d s (R:Result) :
 frame base n i e adr d s -> n<2^64 ->
 cert s item 15 (advance base n (watch base i d)) R.
Proof.
 intros F N. pose proof F as (C&I&E&G&U&A&B).
 pose proof (valid_end _ _ _ _ _ _ E) as H.
 eapply (Invoke.call _ _ _ 12 2).
 - eapply (RlpHeader.call_price (e-i) _ _ _ (plus base i)).
   + exact C.
   + lia.
   + exact U.
   + rewrite <- (diff base i e) by lia. apply WordData.sub;[exact A|exact U].
 - intros v t (P&M&D&h&l&k&->&K). apply Walker.after_scope;try discriminate.
   apply (finish_item base n i e adr d _ h l k).
   + apply introduce;try discriminate. exact (after_call _ _ _ _ _ _ _ _ F P D).
   + cbn [eval ref set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
   + exact M.
   + exact K.
   + exact N.
Qed.
Theorem price_step base n s m (R:Result) : n<2^64 -> valid base n m s -> enabled cond s ->
 0<m /\ cert (dec_clock s) step 15 (advance base n m) R.
Proof.
 intros N F G. destruct (active _ _ _ _ F G) as (i&e&adr&d&K&->).
 split;[unfold watch;lia|]. pose proof (on_tick _ _ _ _ _ _ _ K) as T.
 pose proof T as (C&I&E&A&U&B&H). pose proof (valid_end _ _ _ _ _ _ E).
 pose proof (WordData.compare (dec_clock s) Equal (ref pos) (ref stop) _ _ U B) as Q.
 rewrite same in Q by lia. eapply Contract.choose;[exact Q| |].
 - intros L;apply N.eqb_eq in L;subst e. exact (pop_ok _ _ _ _ _ _ _ _ T).
 - intros _. exact (read_item _ _ _ _ _ _ _ _ T N).
Qed.
