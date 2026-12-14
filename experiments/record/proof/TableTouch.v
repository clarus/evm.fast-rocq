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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Iteration Affine Access QuietRead TablesRead AuditCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma through s p x q r t z : proper s -> Contract.test s ge false ->
 evaluate (Seq (If ge p Skip) (Dec x One (panLang.Load One z) q),s)=(Some (panSem.Return r),t) ->
 reads s z.
Proof.
 intros P A E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold Contract.test in A;rewrite A in E.
 change ((let '(r0,u):= evaluate (Skip,s) in
  match r0 with None=>evaluate (Dec x One (panLang.Load One z) q,u)|_=>(r0,u) end)=(Some (panSem.Return r),t)) in E.
 rewrite (evaluate_unfold Skip s) in E;cbn [evaluate_body] in E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s (panLang.Load One z)) as [v|] eqn:G;[exact (word_read z _ P _ G)|discriminate E].
Qed.
Lemma must s i n r t : proper s -> has ordinal (W i) s ->
 gives s (field_at (ref tName) 24) (W n) -> i<n<2^64 ->
 evaluate (routine guestFn_htab_item,s)=(Some (panSem.Return r),t) ->
 reads s (order_at (ref tName) ordinal).
Proof.
 intros C A B L E. eapply through;[exact C| |exact E].
 pose proof (atleast s (ref ordinal) _ _ _ A B ltac:(lia) ltac:(lia)) as K.
 rewrite (proj2 (N.leb_gt n i) ltac:(lia)) in K;exact K.
Qed.
Lemma address s a k w : gives s (field_at a k) w -> exists z,gives s a z.
Proof.
 intros H. destruct (Access.load _ _ _ H) as (x&D&_).
 apply sum_eval in D as (z&u&Z&_);exists z;exact Z.
Qed.
Lemma called s t x sh a i p j n :
 proper s -> has i (W j) s -> gives s (field_at a 24) (W n) -> j<n<2^64 ->
 evaluate (DecCall x sh item [a;ref i] p,s)=(None,t) ->
 reads s (order_at a i).
Proof.
 intros C I A H E. destruct (address _ _ _ _ A) as [z Z].
 unfold gives in Z.
 assert (B:OPT_MMAP (eval s) [a;ref i]=Some [V z;V (W j)]).
 { cbn [OPT_MMAP];rewrite Z,(WordData.var _ _ _ I);reflexivity. }
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E. rewrite B,(proj1 C) in E.
 unfold lookup_code,item in E;rewrite code_htab_item in E.
 cbn [binding guestFn_htab_item] in E.
 destruct (_ && _)%bool in E;[|discriminate E].
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (_, _)) as [[[| | | |v| | ]|] u] eqn:F;try discriminate E.
 match type of F with evaluate (_,?s0)=_ => set (h:=s0) in * end.
 assert (O:has ordinal (W j) h) by reflexivity.
 assert (T:eval s a=eval h (ref tName)) by (rewrite Z;reflexivity).
 assert (K:gives h (field_at (ref tName) 24) (W n)).
 { unfold gives;rewrite <- (field_eq s h a _ 24 eq_refl eq_refl eq_refl T);exact A. }
 unfold reads;rewrite (same_order s h a _ _ _ eq_refl eq_refl eq_refl T I O).
 exact (must h j n v u C O K H F).
Qed.
