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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract AtCall Progressive HeaderRange Octets SizeBytes CheckCode AuditCode EncodeCode DigitBounds.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma fall x b p a : motion MinusOne x p=Some true -> bound p a ->
 under (small x b) (While (Cmp Lower (lit 0) (ref x)) p) (b*(1+a)).
Proof.
 intros A K. apply (counted _ _ _ (Fall false x (lit 0))).
 - unfold plan,Credits.choose,steps,ref,lit;cbn beta iota. rewrite A;reflexivity.
 - intros s (w&H&L). cbn [credit]. rewrite (value_has _ _ _ _ H).
   cbn [ReachGuard.index];lia.
 - intros;assumption.
 - intros s r t (w&H&L) G E R.
   pose proof (proj2 (MotionProof.sound _ _ _ _ A _ (dec_clock s) _ _ H E
     ltac:(destruct r as [[]|];try contradiction;exact I))) as Y.
   exists (word_sub w (W 1));split;[exact Y|].
   destruct (ReachGuard.test false _ _ _ G) as (a1&z&V&U&D).
   change (has x z s) in U. unfold has in H,U;rewrite H in U;injection U as U;subst z.
   pose proof (retreat false w ltac:(change (0<w2n w);change (w2n a1<w2n w) in D;lia)) as D'.
   change (w2n (word_sub w (W 1))+1=w2n w) in D';lia.
 - exact (forget _ _ _ K).
Qed.
Lemma put b : under (small lim b) (routine guestFn_rlp_put_be) (b*(1+0)+0).
Proof.
 cbn [routine guestFn_rlp_put_be body].
 eapply (define_under _ (small ix b)).
 - intros s a [w [H L]] E. change (Some _=Some a) in E || change (FLOOKUP (locals s) lim=Some a) in E.
   unfold has in H. rewrite H in E;injection E as E;subst a. exists w;split;[apply WordData.local|assumption].
 - eapply (sequence _ (fun _=>True));[|intros;exact I|apply forget,leaf;exact I].
   apply fall;[reflexivity|]. apply (Mapped.chain _ _ 0 0);[apply leaf;exact I|].
   apply (Mapped.chain _ _ 0 0);apply leaf;exact I.
Qed.
Definition ll := strlit "ll".
Lemma wanted x y a : demand (small a 8) (strlit "rlp_put_be") [x;y;ref a] (8*(1+0)+0).
Proof.
 intros s C (w&H&L) args p loc ret E F.
 cbn [OPT_MMAP] in E. change (eval s (ref a)=Some (V w)) in H;rewrite H in E.
 destruct (eval s x),(eval s y);try discriminate E. injection E as E;subst args.
 unfold lookup_code in F;rewrite code_rlp_put_be in F. cbn [binding guestFn_rlp_put_be] in F.
 destruct (_ && _)%bool in F;[|discriminate F]. injection F as X T U;subst.
 apply put;[exact C|exists w;split;[reflexivity|exact L]].
Qed.
Ltac cold := first [apply leaf;exact I|eapply Mapped.chain;[cold|cold]|eapply Mapped.fork;[cold|cold]].
Ltac payment :=
 eapply relax;
 [repeat (eapply Mapped.chain;[cold|]);
  apply start;
  eapply (call_under _ (small ll 8));[exact Octets.cost|apply SizeBytes.exposed| |];
  [intros s t v _ (w&->&H);exists w;split;[apply WordData.local|exact H]|
   eapply small_seq;[reflexivity|apply forget; cold|];
   eapply (sequence _ (fun _=>True));[apply AtCall.direct;[apply wanted|exact I]|intros;exact I|apply forget;cold]]
 |reflexivity].
Theorem header : callee (strlit "rlp_write_header") 18.
Proof.
 eapply as_callee;[exact code_rlp_write_header|]. cbn [routine guestFn_rlp_write_header body]. payment.
Qed.
Theorem word : callee (strlit "rlp_encode_word") 18.
Proof.
 eapply as_callee;[exact code_rlp_encode_word|]. cbn [routine guestFn_rlp_encode_word body]. payment.
Qed.
