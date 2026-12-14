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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration HeaderRange BlockCode Octets.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.cakeml.semantics Require Import ast.
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition valName := strlit "v".
Definition write := Assign Local lim (Op Add [ref lim;lit 1]).
Definition reading i s := small lim (8-i) s /\ bytes (number valName s)<=i /\ i<=8.
Lemma step s i (R:Result) : reading i s -> enabled (nz valName) s ->
 0<i /\ cert (dec_clock s) (advance valName write) 0 (Iteration.credit reading i) R.
Proof.
 intros [[w [A B]] [D J]] G. destruct (live _ _ G) as [v [V0 V1]].
 rewrite (numeric _ _ _ V0) in D. pose proof (shrink _ V1) as U. split;[lia|].
 unfold advance,write. eapply (Invoke.write_local _ _ _ (V (word_lsr v 8))).
 - unfold has in V0; cbn [eval ref lit dec_clock locals set_clock]. rewrite V0;reflexivity.
 - set (t:=set_var valName (V (word_lsr v 8)) (dec_clock s)).
   assert (Y:has lim w t) by (apply fresh_scope;[discriminate|exact A]).
   eapply Invoke.assign;[apply WordData.add;[exact Y|apply lit_ok]|].
   exists (i-1). split;[lia|].
   split.
   + eexists;split;[apply WordData.local|]. rewrite after_add.
     * change (w2n (W 1)) with 1;lia.
     * change (w2n (W 1)) with 1;unfold last;lia.
   + split;[|lia]. rewrite (numeric _ valName (word_lsr v 8)) by
       (apply fresh_scope;[discriminate|apply WordData.local]).
     rewrite word_lsr_n2w_div,w2n_n2w. change (dimword 64) with (2^64).
     change (2^8) with 256. rewrite N.mod_small by (pose proof (word_span v);lia). lia.
Qed.
Definition result (a:v 64) := exists w,a=V w /\ w2n w<=8.
Theorem length s : cert s (routine guestFn_rlp_be_len) 8 never (fun v _=> result v).
Proof.
 cbn [routine guestFn_rlp_be_len body].
 eapply let_in;[apply lit_ok|].
 eapply Contract.seq with (a:=8*(1+0)) (b:=0) (T:=small lim 8).
 - eapply iterations with (J:=reading).
   + intros i u [[w [A B]] _] _. exists w;split;[exact A|lia].
   + intros;apply step;assumption.
   + split;[apply HeaderRange.known;lia|]. split;[|lia].
     apply bytes_cap. unfold number. destruct (FLOOKUP _ _) as [[[z]| | ]|];try reflexivity;apply word_span.
 - intros t (w&H&L). eapply Contract.done;[exact (WordData.var _ _ _ H)|]. exists w;auto.
Qed.
Theorem exposed (P:Inv) xs : confirms P (strlit "rlp_be_len") xs result.
Proof.
 intros s C I args E q loc ret L v t F. unfold lookup_code in L;rewrite code_rlp_be_len in L.
 cbn [binding guestFn_rlp_be_len] in L;destruct (_ && _)%bool in L;[|discriminate L].
 injection L as Q U R;subst;exact (proj2 (length _ _ _ F)).
Qed.
