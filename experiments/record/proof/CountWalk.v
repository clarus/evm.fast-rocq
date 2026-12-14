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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards Affine Access WordData Cyclic Volume WalkCost HeaderReturn RlpHeader ReadFrame ValidateList BlockCode Measured ItemTotal.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Implicit Types (base:word 64).
Definition off := strlit "off".
Definition total := strlit "total".
Definition count := strlit "count".
Definition more := Cmp Lower (ref off) (ref len).
Definition step :=
 DecCall total One ItemTotal.name [Op Add [ref ptr;ref off];Op Sub [ref len;ref off]]
 (Seq (Assign Local off (Op Add [ref off;ref total]))
      (Assign Local count (Op Add [ref count;lit 1]))).
Definition start base n i s :=
 proper s /\ has ptr base s /\ has len (W n) s /\ has off (W i) s /\ i<=n.
Definition inv base n s := exists i, start base n i s.
Definition portion base n i := volume (plus base i) (n-i).
Definition remaining base n s := 36+68*portion base n (number off s).
Definition again base n i s u :=
 exists m,0<m /\ m<=n-i /\ mapped (plus base i) /\
   start base n (i+m) u /\ clock s<=1+amount (plus base i) m+clock u.
Lemma count_step base n i s :
 start base n i s -> n<2^64 ->
 cert s step (1+amount (plus base i) (n-i)+0) (again base n i s) any.
Proof.
 intros (P&X&N&I&E) U. eapply Invoke.call.
 - apply ItemTotal.call_price;[exact P|lia|apply WordData.add;[exact X|exact I]|apply sub_n;[exact N|exact I|lia|exact U]].
 - intros v t (H&m&L&B&M&->&K).
   eapply (write_local _ _ _ (V (W (i+m)))).
   + apply add_n;apply var;[apply fresh_scope;[discriminate|exact I]|apply local].
   + intros r u D. rewrite evaluate_unfold in D;cbn [evaluate_body] in D.
     destruct (eval _ _) as [v|];[|injection D as A Z;subst;split;[lia|exact Corelib.Init.Logic.I]].
     destruct (is_valid_value _ _ _ _);[|injection D as A Z;subst;split;[lia|exact Corelib.Init.Logic.I]].
     injection D as A Z;subst r u. split;[reflexivity|]. exists m.
     split;[exact L|]. split;[exact B|]. split;[exact M|]. split;[|exact K].
     split;[exact H|]. split.
     * apply FlowCheck.after_scope;[discriminate|]. cbn [set_kvar].
       do 3 (apply fresh_scope;[discriminate|]);exact X.
     * split.
       -- apply FlowCheck.after_scope;[discriminate|]. cbn [set_kvar].
          do 3 (apply fresh_scope;[discriminate|]);exact N.
       -- split;[|lia]. apply FlowCheck.after_scope;[discriminate|].
          cbn [set_kvar]. apply fresh_scope;[discriminate|apply local].
Qed.
Lemma cursor base n i s : start base n i s -> n<2^64 -> number off s=i.
Proof.
 intros (_&_&_&A&L) U. rewrite (numeric _ _ _ A),natural by lia;reflexivity.
Qed.
Lemma split_item base i n m : i<=n -> n<2^64 -> m<=n-i ->
 portion base n i=volume (plus base i) m+portion base n (i+m).
Proof.
 intros I N M. unfold portion.
 replace (n-i) with (m+(n-(i+m))) by lia.
 rewrite split_volume by lia. rewrite append. reflexivity.
Qed.
Theorem paid_steps base n : n<2^64 -> pays more step (inv base n) (remaining base n).
Proof.
 intros N s (i&A) G r t E.
 pose proof A as (P&X&L&I&U).
 assert (K:start base n i (dec_clock s)) by (split;[exact P|repeat split;assumption]).
 destruct (count_step _ _ _ _ K N r t E) as [B H].
 cbn [clock dec_clock set_clock] in B. unfold remaining. rewrite (cursor _ _ _ _ A N).
 split.
 - unfold portion,amount in *;lia.
 - intros Y. destruct r as [[| | | | | | ]|];try contradiction.
   destruct H as (m&V&D&Z&F&T). split;[exists (i+m);exact F|].
   rewrite (cursor _ _ _ _ F N).
   pose proof (split_item base i n m U N D) as J.
   pose proof (unit (plus base i) m ltac:(lia) ltac:(lia) Z).
   cbn [clock dec_clock set_clock] in T;unfold amount in T;lia.
Qed.
Definition list_ticks base n := 36+68*volume base n.
Theorem initial base n s : n<2^64 -> start base n 0 s ->
 clock s<=list_ticks base n+clock (snd (evaluate (While more step,s))).
Proof.
 intros N A. pose proof (loop_budget _ _ _ _ (paid_steps base n N) s (ex_intro _ 0 A)) as K.
 unfold remaining,portion in K. rewrite (cursor _ _ _ _ A N),zero,N.sub_0_r in K;exact K.
Qed.
