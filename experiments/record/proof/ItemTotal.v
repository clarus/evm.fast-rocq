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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards Affine Access WordData Cyclic Volume WalkCost HeaderReturn RlpHeader ReadFrame ValidateList BlockCode Measured.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Implicit Types (base:word 64).
Definition name := strlit "rlp_item_total".
Definition check :=
 If (Cmp NotEqual (field 2) (lit 0))
  (Call (Some (None,None)) ValidateList.name
   [Op Add [ref ptr;field 0];field 1]) Skip.
Definition return_size := panLang.Return (Op Add [field 0;field 1]).
Definition child base h d := 1+ValidateList.price (plus base h) d+0.
Definition amount base n := 34+32*volume base n.
Definition receipt s base n (a:v 64) t :=
 exists m,0<m /\ m<=n /\ mapped base /\ a=V (W m) /\ clock s<=amount base m+clock t.
Lemma subprice base h d : h+d<2^64 -> 1+12+child base h d <= amount base (h+d).
Proof.
 intros L. unfold child,amount. rewrite ValidateList.small,(split_volume base _ _ L). lia.
Qed.
Lemma priced base i n : i<=n -> amount base i<=amount base n.
Proof. intros H. pose proof (shrink base i n H);unfold amount;lia. Qed.
Lemma extra s base h d k (Q:Next) :
 proper s -> has ptr base s -> eval s (ref tag)=Some (head3 h d k) -> d<2^64 -> k<2^64 ->
 cert s (Seq check return_size) (child base h d) Q (fun a _=>a=V (W (h+d))).
Proof.
 intros C X E D K. destruct (fields _ _ _ _ E) as (H&L&T).
 unfold child. eapply (Contract.seq _ _ _ _ _ (fun t=>eval t (ref tag)=Some (head3 h d k))).
 - eapply Contract.choose;[exact (cmpnz _ _ _ T K)| |].
   + intros _. eapply Invoke.invoke.
     * eapply ValidateList.call_price;[exact C|exact D|apply WordData.add;[exact X|exact H]|exact L].
     * intros;exact E.
   + intros;apply skip;exact E.
 - intros t A. destruct (fields _ _ _ _ A) as (F&G&_).
   eapply (Contract.done _ _ (V (W (h+d))));[apply add_n;assumption|reflexivity].
Qed.
Theorem body_price base n s : proper s -> n<2^64 -> has ptr base s -> has len (W n) s ->
 cert s (routine guestFn_rlp_item_total) (amount base n) (fun _=>True) (receipt s base n).
Proof.
 intros C U X Y.
 cbn [routine guestFn_rlp_item_total body].
 replace (amount base n) with (1+12+(21+32*volume base n)) by (unfold amount;lia).
 eapply Invoke.call;[apply value_call;exact (RlpHeader.call_price n s (ref ptr) (ref len) base C U X Y)|].
 intros v t [(P&M&A&h&d&k&->&B) Z]. destruct B as (L&D&K&J).
 set (u:=set_var tag (head3 h d k) (set_locals (locals s) t)).
 assert (F:eval u (ref tag)=Some (head3 h d k)).
 { unfold u;cbn [eval ref set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence. }
 pose proof (subprice base h d ltac:(lia)) as H.
 pose proof (priced base (h+d) n D) as T.
 eapply (check_return _ _ _ (child base h d)).
 - exact (extra u base h d k _ P (fresh_scope ptr tag base (set_locals (locals s) t) _ ltac:(discriminate) X)
          F ltac:(lia) ltac:(lia)).
 - unfold amount in *;lia.
 - intros a j E R. exists (h+d). split;[exact L|]. split;[exact D|].
   split;[exact M|]. split;[exact E|].
   change (clock t<=child base h d+clock j) in R.
   change (clock s<=amount base (h+d)+clock j). lia.
Qed.
Definition paid s base n (a:v 64) t :=
 proper t /\ exists m,0<m /\ m<=n /\ mapped base /\ a=V (W m) /\ clock s<=1+amount base m+clock t.
Theorem call_price base n s x y :
 proper s -> n<2^64 -> gives s x base -> gives s y (W n) ->
 target s name [x;y] (amount base n) (paid s base n).
Proof.
 intros C U X Y. apply target_ok;[exact C|]. intros args p loc ret A L.
 cbn [OPT_MMAP] in A. unfold gives in X,Y. rewrite X,Y in A;injection A as J;subst args.
 unfold lookup_code,name in L. rewrite code_rlp_item_total in L.
 change (binding guestFn_rlp_item_total) with
  (Some ([(ptr,One);(len,One)],(routine guestFn_rlp_item_total,One))) in L.
 cbn beta iota in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q G K;subst.
 match goal with |- cert ?st _ _ _ _ => pose proof (body_price base n st C U eq_refl eq_refl) as B end.
 intros r t E;destruct (B _ _ E) as [P H]. split;[exact P|].
 destruct r as [[| | | |a| | ]|];try exact H.
 destruct H as (m&V1&V2&D&->&Y1). split;[exact (proper_end _ _ _ _ E C)|].
 exists m. split;[exact V1|]. split;[exact V2|]. split;[assumption|]. split;[reflexivity|].
 cbn [clock set_locals dec_clock set_clock] in Y1;lia.
Qed.
