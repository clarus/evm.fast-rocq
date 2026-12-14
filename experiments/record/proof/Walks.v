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
From Candidate.Round Require Import Mapped Progress Affine Triple Meter Scoped.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Lemma repeated e p R n b : rank e p R n -> Meter.finite p b ->
 Meter.finite (While e p) (n*(1+b)).
Proof.
 intros [M D].
 intros B. eapply no_test with (P:=fun _=>True);[auto|].
 apply (Scoped.loop _ (fun _=>True) _ _ R).
 - intros;split;[exact I|apply M;assumption].
 - intros s P _ G _. destruct (D s P G) as [L A].
   split;[exact L|]. intros t [_ (r&E&X)] _;split;[exact I|exact (A r t E X)].
 - exact B.
Qed.
Lemma cursor e p x d b : 0<d<=hi -> touch p x -> shifts p x d -> Meter.finite p b ->
 Meter.finite (While e p) (slots d*(1+b)).
Proof.
 intros [P H] A B. pose proof (Affine.step e p x d H A B) as W.
 apply (repeated _ _ (fun s=>1+room (observed (dec_clock s) x) d)). split.
 - intros;apply room_cap,P.
 - intros s Q E. split;[lia|]. intros r u F K. destruct (W _ Q E _ _ F K) as [L G].
   rewrite G. apply N.add_lt_mono_l,room_drop;assumption.
Qed.
Lemma array e p a i d b : 0<d<=hi -> touch p (Op Add [ref a;Panop Mul [ref i;lit d]]) ->
 motion unitUp a p=Some false -> motion unitUp i p=Some true -> Meter.finite p b ->
 Meter.finite (While e p) (slots d*(1+b)).
Proof.
 intros L A X I. eapply cursor;[exact L|exact A|].
 pose proof (sum_shifts _ _ _ _ _ (fixed_var _ _ X)
   (mul_shifts _ _ _ d (shift_var _ _ 1 I))) as K.
 rewrite N.add_0_l,N.mul_1_l in K;exact K.
Qed.
Lemma shifted e p a i d h b : 0<d<=hi -> touch p (offset a i d h) ->
 motion unitUp a p=Some false -> motion unitUp i p=Some true -> Meter.finite p b ->
 Meter.finite (While e p) (slots d*(1+b)).
Proof.
 intros L A X I. apply (cursor _ _ _ _ _ L A (fixed_offset _ _ _ _ _ X I)).
Qed.
