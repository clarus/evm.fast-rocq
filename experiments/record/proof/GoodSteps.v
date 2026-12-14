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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration Guards Affine Access Buffers PairInput BlockRead Requirement Payload DeferredRead Static SliceScan FixedBytes CheckCode MoreCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck BufferCost.
Import panLang.
Definition cheap p b := forall s r t,proper s->evaluate (p,s)=(r,t)->stays r->clock s<=b+clock t.
Lemma ordinary p b : bound p b -> cheap p b.
Proof.
 intros P s r t C E R. specialize (P _ C);rewrite E in P;exact P.
Qed.
Definition price d a b := 1+a+room lo d*(1+b).
Lemma charged e p x d a b : 0<d<=hi -> touch p x -> shifts p x d ->
 bound p a -> cheap p b -> bound (While e p) (price d a b).
Proof.
 intros [L H] T M A B s C.
 set (total:=fun t=>1+a+room (observed (dec_clock t) x) d*(1+b)).
 assert (P:pays e p proper total).
 { intros u K G r t E;split.
   - specialize (A (dec_clock u) K);rewrite E in A;cbn [clock snd dec_clock set_clock] in A.
     unfold total;lia.
   - intro R;split;[exact (proper_end _ _ _ _ E K)|].
     destruct (Affine.step _ _ _ _ H T M _ K G _ _ E R) as [Y D].
     specialize (B (dec_clock u) _ _ K E R);cbn [clock dec_clock set_clock] in B.
     unfold total. rewrite D. pose proof (room_drop _ _ Y L);nia. }
 eapply N.le_trans;[exact (loop_budget _ _ _ _ P _ C)|].
 unfold price,total;apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_r.
 pose proof (room_cap (observed (dec_clock s) x) _ L). unfold slots in H0;lia.
Qed.
Lemma after x h xs p : bound p 33 -> cheap (DecCall x h FixedBytes.name xs p) 46.
Proof. intros B s r t C E R;exact (FixedBytes.called _ _ _ _ _ _ _ C B E R). Qed.
Definition copy (x y:exp 64) := Call (Some (None,None)) copyName [x;y;lit 32].
Lemma copy_cost x y : bound (copy x y) 33.
Proof. apply from_cost;exact (buffer_sound copyName [x;y;lit 32] 32 eq_refl). Qed.
Definition each := 1+4292484194155+33.
Definition keys := price 32 each 46.
Lemma inner e x sh xs a i y q :
 x<>a -> x<>i ->
 motion unitUp a (DecCall x sh FixedBytes.name xs (Seq (copy (pointer a i 32) y) q))=Some false ->
 motion unitUp i (DecCall x sh FixedBytes.name xs (Seq (copy (pointer a i 32) y) q))=Some true ->
 bound q 0 ->
 bound (While e (DecCall x sh FixedBytes.name xs (Seq (copy (pointer a i 32) y) q))) keys.
Proof.
 intros D U M I B. unfold keys;eapply charged.
 - unfold hi;lia.
 - eapply past_call;[apply (DeferredRead.point _ a i);assumption|apply Access.prefix,Requirement.copy32].
 - apply Payload.point_step;assumption.
 - unfold each. eapply Charge.after;[apply sliced_ok;vm_compute;reflexivity|].
   eapply Mapped.chain with (a:=33) (b:=0);[apply copy_cost|exact B].
 - apply after. eapply Mapped.chain with (a:=33) (b:=0);[apply copy_cost|exact B].
Qed.
Definition slices := 2138465857608.
Theorem hashes : callee (strlit "decode_blob_hashes") (1+slices+(1+2+(keys+0))).
Proof.
 eapply as_callee;[exact code_decode_blob_hashes|]. cbn [routine guestFn_decode_blob_hashes body].
 eapply Charge.after with (b:=slices);[apply sliced_ok;vm_compute;reflexivity|].
 eapply Charge.after with (b:=2);[apply sliced_ok;vm_compute;reflexivity|].
 apply Mapped.bind. eapply Mapped.chain;[|apply leaf;exact I].
 eapply inner;[discriminate|discriminate|reflexivity|reflexivity|apply leaf;exact I].
Qed.
Eval vm_compute in keys.
