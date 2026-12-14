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
From Candidate.Round Require Import Mapped Charge Affine Access Contract Invoke Iteration Guards WordData BlockCode RlpRead HeaderReturn.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck ReadLength.
Definition rest := match routine guestFn_rlp_item_header with
 | Seq _ (Dec _ _ _ p)=>p | _=>Skip end.
Lemma classify s t n b : proper t -> still s t -> has len (W n) t -> has firstByte (W b) t ->
 0<n -> n<2^64 -> b<256 -> cert t rest 12 (fun _=>True) (response s n).
Proof.
 intros C A N B P U M. cbn [rest routine guestFn_rlp_item_header body].
 eapply (choose_lt _ b);[exact B|lia|lia| |].
 - intros D. apply (header_done s _ _ 0 1);[exact A|reflexivity|reflexivity|unfold sizes;lia].
 - intros G. eapply (choose_le _ b);[exact B|lia|lia| |].
   + intros H. eapply (let_in _ _ _ _ (V (W (b-128)))).
     * apply sub_n;[exact B|reflexivity|lia|lia].
     * apply (short_string s _ _ (b-128));[exact C|exact A|apply fresh_scope;[discriminate|exact N]|apply local|lia|lia|lia].
   + intros H. eapply (choose_le _ b);[exact B|lia|lia| |].
     * intros J. eapply (let_in _ _ _ _ (V (W (b-183)))).
       -- apply sub_n;[exact B|reflexivity|lia|lia].
       -- apply (HeaderReturn.long s _ _ (b-183));[exact C|exact A|apply fresh_scope;[discriminate|exact N]|apply local|lia|lia|lia|lia].
     * intros J. eapply (choose_le _ b);[exact B|lia|lia| |].
       -- intros K. eapply (let_in _ _ _ _ (V (W (b-192)))).
          ++ apply sub_n;[exact B|reflexivity|lia|lia].
          ++ apply (short s _ _ (b-192));[exact C|exact A|apply fresh_scope;[discriminate|exact N]|apply local|lia|lia|lia|lia].
       -- intros K. eapply (let_in _ _ _ _ (V (W (b-247)))).
          ++ apply sub_n;[exact B|reflexivity|lia|lia].
          ++ apply (HeaderReturn.long s _ _ (b-247));[exact C|exact A|apply fresh_scope;[discriminate|exact N]|apply local|lia|lia|lia|lia].
Qed.
Definition header s n (a:v 64) t := reads s (ref ptr) /\ response s n a t.
Theorem body n s : proper s -> n<2^64 -> has len (W n) s ->
 cert s (routine guestFn_rlp_item_header) 12 (fun _=>True) (header s n).
Proof.
 intros C U N.
 cbn [routine guestFn_rlp_item_header panLang.body].
 eapply Guards.guard;[exact (eq_n s (ref len) (lit 0) n 0 N eq_refl U ltac:(lia))|intros;apply no_rlp;[exact C|lia]|].
 intros G;apply N.eqb_neq in G. apply Contract.dec. intros v E.
 destruct (ReadLength.byte_result _ _ _ E) as (w&->&L).
 pose proof (byte_read _ _ C _ E) as D.
 set (m:=set_var firstByte (ValWord w) s).
 assert (B:has firstByte (W (w2n w)) m) by (rewrite id_n;apply local).
 pose proof (classify s m n (w2n w) C (still_id s)
   (fresh_scope len firstByte (W n) s (ValWord w) ltac:(discriminate) N) B ltac:(lia) U L) as J.
 eapply refine_result;[exact J|intros;exact I|].
 intros a u H. split;[exact D|exact H].
Qed.
Definition name := strlit "rlp_item_header".
Theorem price : callee name 12.
Proof.
 intros args p loc ret L. unfold lookup_code,name in L;rewrite code_rlp_item_header in L.
 change (binding guestFn_rlp_item_header) with
  (Some ([(ptr,One);(len,One)],(routine guestFn_rlp_item_header,Comb [One;One;One]))) in L.
 cbn beta iota in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q T Y;subst.
 intros s C. destruct (FLOOKUP (locals s) len) as [[[w]| | ]|] eqn:N.
 { refine (pay _ _ _ _ _ (body (w2n w) _ C (word_span w) _)).
   rewrite id_n;exact N. }
 all: rewrite evaluate_unfold;cbn [evaluate_body];rewrite fix_clock_evaluate;
 rewrite evaluate_unfold;cbn [evaluate_body eval];unfold len in N;rewrite N;cbn [snd];lia.
Qed.
Definition parsed s n (w:word 64) (v:panSem.v 64) t :=
 proper t /\ mapped w /\ response s n v t.
Theorem call_price n s e z w : proper s -> n<2^64 -> gives s e w -> gives s z (W n) ->
 target s name [e;z] 12 (parsed s n w).
Proof.
 intros C U L D. apply target_ok;[exact C|].
 intros args p loc ret A G. unfold gives in L,D.
 cbn [OPT_MMAP] in A. rewrite L,D in A. injection A as V1;subst args.
 unfold lookup_code,name in G;rewrite code_rlp_item_header in G.
 change (binding guestFn_rlp_item_header) with
  (Some ([(ptr,One);(len,One)],(routine guestFn_rlp_item_header,Comb [One;One;One]))) in G.
 cbn beta iota in G. destruct (_ && _)%bool;[|discriminate G].
 injection G as Q T Y;subst.
 match goal with |- cert ?st _ _ _ _ => pose proof (body n st C U eq_refl) as B end.
 intros r t E;destruct (B _ _ E) as [P H]. split;[exact P|].
 destruct r as [[| | | |a| | ]|];try exact H.
 destruct H as [(x&X&J) R]. split;[exact (proper_end _ _ _ _ E C)|]. split;[|exact R].
 change (Some (V w)=Some (V x)) in X. injection X as X;subst;exact J.
Qed.
