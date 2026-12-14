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
From Candidate.Round Require Import Mapped Charge Progress BlockCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.cakeml.semantics Require Import ast.
From Candidate Require Import GasBilling.
Import panLang.
Definition nz x := Cmp NotEqual (ref x) (lit 0).
Lemma live x s : enabled (nz x) s -> exists w,has x w s /\ 0<w2n w.
Proof.
 intros (v&A&T&_). cbn [nz eval ref lit] in A.
 destruct (FLOOKUP _ _) as [[[w]| | ]|] eqn:W;try discriminate A.
 exists w. split;[exact W|]. destruct (N.eq_dec (w2n w) 0) as [Z|Z];[|lia].
 assert (W0:w=n2w 0) by (rewrite <- Z,n2w_w2n;reflexivity).
 subst w. injection A as V;subst v. discriminate T.
Qed.
Definition bytes n := if n=?0 then 0 else 1+N.log2 n/8.
Lemma bytes_cap n : n<2^64 -> bytes n<=8.
Proof.
 intros H. unfold bytes. destruct (n=?0) eqn:Z;[lia|].
 apply N.eqb_neq in Z. apply N.log2_lt_pow2 in H;lia.
Qed.
Lemma shrink n : 0<n -> bytes (n/256) < bytes n.
Proof.
 intros P. unfold bytes. rewrite (proj2 (N.eqb_neq n 0)) by lia.
 destruct (n/256=?0) eqn:E;[lia|]. apply N.eqb_neq in E.
 assert (0<n/256) by lia.
 pose proof (N.log2_spec (n/256) H) as [K _].
 assert (J:N.log2 (n/256)+8<=N.log2 n).
 { apply N.log2_le_pow2; [lia|]. rewrite N.pow_add_r. change (2^8) with 256. lia. }
 lia.
Qed.
Definition advance x q := Seq (Assign Local x (panLang.Shift Lsr (ref x) (lit 8))) q.
Lemma next x q s w r t : motion unitUp x q=Some false -> has x w s ->
 evaluate (advance x q,s)=(r,t) -> stays r -> has x (word_lsr w 8) t.
Proof.
 intros M A E R.
 assert (K:eval s (panLang.Shift Lsr (ref x) (lit 8))=Some (ValWord (word_lsr w 8))).
 { unfold has in A. cbn [eval ref lit]. rewrite A;reflexivity. }
 unfold advance in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite K in E. destruct (is_valid_value _ _ _ _);[|injection E as U V;subst;contradiction].
 assert (Y:Motion.returns r) by (destruct r as [[]|];try contradiction;exact I).
 refine (proj2 (MotionProof.sound unitUp x q false M (word_lsr w 8) _ _ _ _ E Y)).
 unfold has. cbn [set_kvar set_var locals set_locals]. rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma decreases x q : motion unitUp x q=Some false ->
 rank (nz x) (advance x q) (fun s=>bytes (number x s)) 8.
Proof.
 intro M. split.
 - intros. apply bytes_cap. unfold number. destruct (FLOOKUP _ _) as [[[w]| | ]|];
   try reflexivity. exact (w2n_lt w).
 - intros s P G. destruct (live _ _ G) as (w&A&B).
   assert (I:number x s=w2n w) by (unfold has in A;unfold number;rewrite A;reflexivity).
   rewrite I. pose proof (shrink _ B) as J. split;[lia|].
   intros r t E R. pose proof (next _ _ (dec_clock s) w _ _ M A E R) as X.
   unfold number,has in *. rewrite X. change (bytes (w2n (word_lsr w 8)) < bytes (w2n w)). rewrite word_lsr_n2w_div,w2n_n2w.
   change (dimword 64) with (2^64). change (2^8) with 256.
   pose proof (w2n_lt w) as L. change (w2n w < 2^64) in L.
   rewrite N.mod_small by lia. exact J.
Qed.
Theorem cost : callee (strlit "rlp_be_len") 8.
Proof.
 eapply as_callee;[exact code_rlp_be_len|].
 cbn [routine guestFn_rlp_be_len body]. apply Mapped.bind.
 apply (Mapped.chain _ _ (8*(1+0)) 0);[|apply leaf;exact I].
 eapply repeat_cost;[apply decreases;reflexivity|].
 apply (Mapped.chain _ _ 0 0);apply leaf;exact I.
Qed.
