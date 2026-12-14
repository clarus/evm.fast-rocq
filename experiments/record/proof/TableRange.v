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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration Affine Access HeaderRange LastDigit QuietRead TablesRead TableTouch.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition signed (w:word 64) n := w2n w=n /\ n<2^63.
Definition test i c := Cmp Less (ref i) (ref c).
Lemma comparison (a b:word 64) : w2n a<2^63 ->
 ReachGuard.index true a < ReachGuard.index true b -> w2n a<w2n b<2^63.
Proof.
 intros A B. rewrite (signed_index _ A) in B. unfold ReachGuard.index in B.
 pose proof (word_span b) as K. destruct (_<=?w2n b) eqn:L;
 [apply N.leb_le in L|apply N.leb_gt in L];lia.
Qed.
Definition frame (a:exp 64) i c s :=
 (exists j,has i (W j) s /\ j<2^63) /\ eval s (field_at a 24)=FLOOKUP (locals s) c.
Lemma live a i c s : frame a i c s -> enabled (test i c) s ->
 exists j n,has i (W j) s /\ has c (W n) s /\ gives s (field_at a 24) (W n) /\ j<n<2^63.
Proof.
 intros [(j&Y&L) E] G.
 destruct (ReachGuard.test true _ _ _ G) as [w [v [M [N B]]]].
 change (has i w s) in M. unfold has in M,Y. rewrite Y in M. injection M as M;subst w.
 destruct (comparison (W j) v ltac:(rewrite natural by lia;exact L) B) as [V0 H].
 rewrite natural in V0 by lia.
 exists j,(w2n v). rewrite id_n;split;[exact Y|split;[exact N|]].
 split;[unfold gives;rewrite E;exact N|lia].
Qed.
Definition agrees a s t := eval s a=eval t a.
Lemma rank i a j s t : has i (W j) s -> has i (W (j+1)) t ->
 eval s (field_at a 48)=eval t (field_at a 48) ->
 reads s (order_at a i) ->
 1+room (observed t (order_at a i)) 8 < 1+room (observed s (order_at a i)) 8.
Proof.
 intros I J D (w&H&M).
 apply sum_eval in H as (u&v&U&V0&Z).
 pose proof (LastDigit.mul _ _ _ 8 (WordData.var _ _ _ I)) as K.
 change (gives s (Panop Mul [ref i;lit 8]) v) in V0. unfold gives in K,V0.
 rewrite K in V0;injection V0 as V0;subst v.
 assert (G:gives s (order_at a i) w) by (rewrite Z;apply WordData.add;[exact U|exact K]).
 assert (Y:gives t (order_at a i) (word_add w (W 8))).
 { rewrite Z,<- WORD_ADD_ASSOC. unfold W;rewrite word_add_n2w.
   replace (j*8+8) with ((j+1)*8) by lia.
   apply WordData.add;[rewrite D in U;exact U|apply LastDigit.mul;exact J]. }
 unfold observed. unfold gives,V,ValWord in G,Y;rewrite G,Y.
 change (1+room (w2n (word_add w (W 8))) 8 <1+room (w2n w) 8).
 rewrite after_add,natural by (unfold last,mapped,hi in *;try rewrite natural by lia;lia).
 apply N.add_lt_mono_l,room_drop;[exact M|lia].
Qed.
Lemma step a i c s t p :
 motion unitUp i p=Some true -> motion unitUp c p=Some false ->
 clean p -> (forall s t,proper s->evaluate (p,s)=(None,t)->agrees a s t) ->
 (forall s t j n, proper s->has i (W j) s -> gives s (field_at a 24) (W n) -> j<n<2^64 ->
   evaluate (p,s)=(None,t)-> reads s (order_at a i)) ->
 proper s -> (exists j n,has i (W j) s /\ has c (W n) s /\ gives s (field_at a 24) (W n) /\ j<n<2^63) -> evaluate (p,s)=(None,t) ->
 frame a i c t /\ 1+room (observed t (order_at a i)) 8 < 1+room (observed s (order_at a i)) 8.
Proof.
 intros A B P X F C G E. destruct G as (j&n&I&N&D&L).
 pose proof (proj2 (MotionProof.sound _ _ _ _ A _ _ _ _ I E Logic.I)) as I'.
 assert (Y:has i (W (j+1)) t).
 { unfold W;rewrite <- word_add_n2w. exact I'. }
 destruct (evaluate_invariants _ _ _ _ E) as [M [_ [_ [_ [_ [S _]]]]]].
 pose proof (field_eq _ _ _ _ 24 M S (proj1 (P _ _ _ C E)) (X _ _ C E)) as K.
 split.
 - split;[exists (j+1);split;[assumption|lia]|].
   rewrite <- K. unfold gives in D;rewrite D. symmetry;exact (proj2 (MotionProof.sound _ _ _ _ B _ _ _ _ N E Logic.I)).
 - eapply rank;[exact I|exact Y|exact (field_eq _ _ _ _ _ M S (proj1 (P _ _ _ C E)) (X _ _ C E))|].
   exact (F s t _ _ C I D ltac:(lia) E).
Qed.
