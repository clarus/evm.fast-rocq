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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards WordData BlockCode Scan HeaderReturn.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck InputGuard.
Definition arena := strlit "scratch_ptr".
Definition here s x w := FLOOKUP (globals s) x=Some (V w).
Definition next (w:word 64) := align 3 (word_sub w (W 24)).
Theorem below w : mapped (next w) -> w2n (next w)+24<=w2n w.
Proof.
 unfold mapped,next. rewrite w2n_align.
 change (2^3) with 8. intros A. pose proof (word_span w).
 destruct (N.le_gt_cases 24 (w2n w)) as [B|B].
 - rewrite word_sub_w2n;[|rewrite word_ls_w2n;apply N.leb_le;exact B].
   change (w2n (W 24)) with 24;lia.
 - rewrite w2n_sub in A. change (dimword 64) with (2^64) in A.
   change (w2n (W 24)) with 24 in A. rewrite N.mod_small in A by lia.
   unfold hi in A;lia.
Qed.
Definition allocation s (a:v 64) t :=
 proper t /\ memory t=memory s /\ exists w,here s arena w /\ a=V (next w) /\ here t arena (next w).
Lemma trapped s xs b (Q:Next) (R:Result) : proper s -> 1<=b ->
 cert s (Call (Some (None,None)) panic xs) b Q R.
Proof.
 intros C K. apply (stop _ 0);[exact C| |apply (basic_ok _ _);vm_compute;reflexivity|exact K].
 intros args p loc ret E. rewrite (trap_lookup _ _ _ _ E). exact trap_no_value.
Qed.
Definition valueName := strlit "q".
Definition formula := Op And [Op Sub [ref ptr;ref lim];Op Sub [lit 0;lit 8]].
Lemma mask w :
 word_and (word_sub w (W 24)) (word_sub (W 0) (W 8))=next w.
Proof. unfold next. rewrite align_bitwise_and;reflexivity. Qed.
Lemma expression s a b : has lim (W 24) s ->
 eval s (ref ptr)=Some a -> eval s formula=Some b ->
 exists w,a=V w /\ b=V (next w).
Proof.
 intros N P E. unfold formula in E;cbn [eval OPT_MMAP lit ref] in E.
 cbn [eval ref] in P. unfold has in N. rewrite P,N in E.
 destruct a as [[w]| | ];try discriminate E.
 exists w;split;[reflexivity|].
 change (Some (V (word_and (word_sub w (W 24))
  (word_and (word_sub (W 0) (W 8)) (word_1comp (W 0)))))=Some b) in E.
 change (word_1comp (W 0)) with (@word_T 64) in E.
 rewrite (proj1 (proj2 (WORD_AND_CLAUSES _))),mask in E;congruence.
Qed.
Lemma here_set s x w : here (set_global x (V w) s) x w.
Proof.
 unfold here. cbn [set_global globals set_globals]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Theorem scratch s : proper s -> has lim (W 24) s ->
 cert s (routine guestFn_scratch_alloc) 1 (fun _=>True) (allocation s).
Proof.
 intros C N. cbn [routine guestFn_scratch_alloc body].
 apply Contract.dec. intros a A.
 apply Guards.ignore;[intros;apply trapped;[exact C|lia]|].
 apply Contract.dec. intros b E.
 set (m:=set_var ptr a s).
 assert (K:has lim (W 24) m) by (apply fresh_scope;[discriminate|exact N]).
 assert (P:eval m (ref ptr)=Some a).
 { unfold m;cbn [eval ref set_var set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence. }
 destruct (expression m a b K P E) as (w&->&->).
 apply Guards.ignore;[intros;apply trapped;[exact C|lia]|].
 eapply (write_global _ _ _ (V (next w)));[apply local|].
 eapply (Contract.done _ _ (V (next w)));[apply local|].
 split;[exact C|]. split;[reflexivity|]. exists w;split;[exact A|].
 split;[reflexivity|apply here_set].
Qed.
Definition name := strlit "scratch_alloc".
Theorem call_price s : proper s -> target s name [lit 24] 1 (allocation s).
Proof.
 intros C. apply target_ok;[exact C|]. intros args p loc ret A L.
 cbn [OPT_MMAP lit eval] in A. injection A as V1;subst args.
 unfold lookup_code,name in L;rewrite code_scratch_alloc in L.
 change (binding guestFn_scratch_alloc) with (Some ([(lim,One)],(routine guestFn_scratch_alloc,One))) in L.
 cbn beta iota in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q U K;subst. match goal with |- cert ?st _ _ _ _=>exact (scratch st C eq_refl) end.
Qed.
