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
From Candidate.Round Require Import Mapped Charge WordData Access Octets Cyclic FiniteWalk Projected Link LinkInverse LinkFrame LinkMatch Buffers Meter Quiet MoreCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From InitE.InitE Require Import Parameters.
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (m:bool) (w z b:word 64).
Definition words := 3888119741.
Local Transparent ordinaryDomain.
Lemma place s w : proper s -> memaddrs s w -> exists i,i<words /\ w=W (lo+i*8).
Proof.
 intros [_ M] H. rewrite M in H. unfold ordinaryDomain in H.
 apply pan_globalsProof.in_addresses in H as (i&E&B).
 exists i;split;[exact B|]. change (w=(n2w 2701131776+n2w i*n2w 8:word 64)%w) in E.
 rewrite E,word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Local Opaque ordinaryDomain.
Definition wordStamp m (a:VM) s x :=
 x<words /\ Link.valid m s /\ FLOOKUP (locals s) n=Some (Val (memory a (W (lo+x*8)))).
Lemma exact_label m a s w b z : locked m a s -> arc m s w b z ->
 exists x,wordStamp m a (arrive m s b w z) x.
Proof.
 intros [P [M _]] [_ [_ (v&F&G)]].
 destruct (Access.load _ _ _ G) as [y [_ [A C]]].
 assert (Q:memaddrs s y) by (destruct m;exact A).
 assert (K:V z=Val (memory s y)) by (destruct m;exact C).
 destruct (place _ _ P Q) as (i&D&->).
 exists i. split;[exact D|split;[apply remember_parent|]].
 rewrite <- M,<- K. apply arrived.
Qed.
Lemma after m a s t : locked m a s -> hit m s t -> locked m a t /\ exists x,wordStamp m a t x.
Proof.
 intros P A. destruct (live _ _ (proj1 A)) as [w [W _]].
 destruct (LinkInverse.shape _ _ _ _ W A) as [b [z [F ->]]].
 split;[apply constant;exact P|apply exact_label;assumption].
Qed.
Lemma collapse m a s t x : wordStamp m a s x -> wordStamp m a t x ->
 FLOOKUP (locals s) n=FLOOKUP (locals t) n.
Proof. intros [_ [_ H]] [_ [_ K]];congruence. Qed.
Lemma forced m a s t u x :
 locked m a s -> locked m a t -> wordStamp m a s x -> wordStamp m a t x ->
 hit m s u -> done guard (trace m) t ->
 exists v y,hit m t v /\ wordStamp m a u y /\ wordStamp m a v y.
Proof.
 intros P Q [_ [_ H]] [_ [K J]] F R.
 destruct (live _ _ (proj1 F)) as [w [W _]].
 assert (T:has n w t) by (unfold has in *;congruence).
 destruct (LinkInverse.shape _ _ _ _ W F) as [b [z [C E]]].
 pose proof (LinkMatch.copy _ _ _ _ _ _ _ P Q W T C) as D.
 destruct (exact_label _ _ _ _ _ _ P C) as [y [Y [Z L]]].
 exists (arrive m t b w z),y. split.
 - split;[exact (live_again _ _ _ _ W T (proj1 F) R)|].
   exists None;split;[exact (execute _ _ _ _ _ T K D)|exact I].
 - subst u;split;[split;[exact Y|split;assumption]|].
   split;[exact Y|split;[apply remember_parent|]].
   pose proof (arrived m s b w z) as U. unfold has in U.
   rewrite <- L,U. apply arrived.
Qed.
Theorem cost m : Meter.finite (While guard (trace m)) 3888119743.
Proof.
 apply (limited guard (trace m) 0 words (locked m) (wordStamp m)).
 - apply promote,from_cost;apply (charge_sound installed _ none_ok). destruct m;reflexivity.
 - intros s P;split;[exact P|repeat split;reflexivity].
 - exact (after m).
 - intros a s x [H _];exact H.
 - exact (forced m).
Qed.
Theorem seek : child blank (strlit "htab_find_leaf") 3888119743.
Proof.
 eapply Meter.assign;[exact code_htab_find_leaf|].
 change (Meter.finite (routine guestFn_htab_find_leaf) 3888119743).
 cbn [routine guestFn_htab_find_leaf body].
 do 3 apply Quiet.dec.
 eapply Meter.widen;[eapply Quiet.seq;[exact (cost false)|apply promote,leaf;exact I]|reflexivity].
Qed.
