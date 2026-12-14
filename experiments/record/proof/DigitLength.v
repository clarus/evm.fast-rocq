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
From Candidate.Round Require Import Mapped WordData Under HeaderRange Contract Invoke Iteration DivideCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition answer l (a:v 64) t := exists w,a=V w /\ w2n w<=l.
Definition down := Cmp Lower (lit 0) (ref lim).
Definition digit e := Seq (If e (panLang.Return (ref lim)) Skip)
 (Assign Local lim (Op Sub [ref lim;lit 1])).
Definition run l i s := i<=l /\ exists w,has lim w s /\ w2n w=i.
Lemma step e l i s : run l i s -> enabled down s ->
 0<i /\ cert (dec_clock s) (digit e) 0 (Iteration.credit (run l) i) (answer l).
Proof.
 intros [L [w [A <-]]] G.
 destruct (ReachGuard.test false _ _ _ G) as [v [z [V [Z P]]]].
 change (has lim z s) in Z. unfold has in Z,A;rewrite A in Z;injection Z as X;subst z.
 change (w2n v<w2n w) in P;split;[lia|].
 unfold digit. eapply (Contract.seq _ _ _ 0 0 (fun t=>t=dec_clock s)).
 - apply split_if.
   + intros. eapply Contract.done;[exact (WordData.var (dec_clock s) _ _ A)|]. exists w;auto.
   + intros;apply Contract.skip;reflexivity.
 - intros t ->. eapply Invoke.assign;[apply WordData.sub;[exact A|apply lit_ok]|].
   pose proof (retreat false w ltac:(change (0<w2n w);lia)) as D.
   change (w2n (word_sub w (W 1))+1=w2n w) in D.
   exists (w2n (word_sub w (W 1)));split;[lia|]. split;[lia|]. eexists;split;[apply WordData.local|reflexivity].
Qed.
Lemma length_ok s l : small lim l s ->
 cert s (routine guestFn_digits_len) l (fun _=>True) (answer l).
Proof.
 intros (w&A&B). cbn [routine guestFn_digits_len body].
 eapply Contract.widen;[eapply (Contract.seq _ _ _ (w2n w*(1+0)) 0 (fun _=>True))|lia].
 - eapply iterations with (b:=0) (n:=w2n w) (J:=run l).
   + intros;exact I.
   + intros;apply step;assumption.
   + split;[assumption|exists w;auto].
 - intros t _. eapply Contract.done;[apply lit_ok|]. exists (W 0);split;[reflexivity|rewrite natural by lia;lia].
Qed.
Definition name := strlit "digits_len".
Lemma aim l s x y w : proper s -> gives s y w -> w2n w<=l ->
 target s name [x;y] l (answer l).
Proof.
 intros C U H. apply target_ok;[exact C|].
 intros args p loc ret E L. cbn [OPT_MMAP] in E. unfold gives in U;rewrite U in E.
 destruct (eval s x);[|discriminate E]. injection E as E;subst args.
 unfold lookup_code,name in L;rewrite code_digits_len in L.
 cbn [binding guestFn_digits_len] in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q T Y;subst. apply length_ok. exists w;split;[reflexivity|assumption].
Qed.
