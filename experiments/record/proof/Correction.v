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
From Candidate.Round Require Import Mapped Charge Buffers Progress Affine WordData Under HeaderRange Contract Invoke Iteration.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition again := strlit "again".
Definition qhat := strlit "qhat".
Definition rhat := strlit "rhat".
Definition vsec := strlit "vsec".
Definition radix : N := 4294967296.
Definition reduce := Cmp Equal (ref again) (lit 1).
Definition test (x:exp 64) := Cmp Lower x (Panop Mul [ref qhat;ref vsec]).
Definition adjust (e x y:exp 64) := Seq (Assign Local again (lit 0))
 (If e (If (test x) (Seq (Assign Local qhat (Op Sub [ref qhat;lit 1]))
  (Seq (Assign Local rhat y) (Assign Local again (lit 1)))) Skip) Skip).
Lemma positive s x (w v:word 64) : has qhat w s -> gives s (test x) v -> v<>n2w 0 -> 0<w2n w.
Proof.
 intros A B K. destruct (N.eq_dec (w2n w) 0) as [Z|];[|lia].
 assert (W0:w=n2w 0) by (rewrite <- Z,n2w_w2n;reflexivity). subst w.
 unfold has in A. unfold gives in B. cbn [test eval OPT_MMAP ref] in B.
 destruct (eval s x) as [[[z]| | ]|];try discriminate B.
 rewrite A in B. destruct (FLOOKUP (locals s) vsec) as [[[u]| | ]|];try discriminate B.
 change (Some (ValWord (if word_cmp Lower z (word_mul (n2w 0) u) then n2w 1 else n2w 0))=Some (V v)) in B.
 rewrite (proj1 (WORD_MULT_CLAUSES u u)) in B. cbn [word_cmp] in B.
 rewrite word_lo_w2n in B. change (w2n (n2w 0:word 64)) with 0 in B.

 replace (w2n z<?0) with false in B by (symmetry;apply N.ltb_ge;lia).
 injection B as B;congruence.
Qed.
Definition fuel s := if number again s=?1 then 1+number qhat s else 0.
Lemma enabled_fuel s : enabled reduce s -> fuel s=1+number qhat s.
Proof.
 intros (v&E&B&_). cbn [reduce eval ref lit] in E.
 destruct (FLOOKUP (locals s) again) as [[[w]| | ]|] eqn:A;try discriminate E.
 change (Some (ValWord (if word_cmp Equal w (n2w 1) then n2w 1 else n2w 0))=Some (ValWord v)) in E.
 rewrite eqw in E. change (w2n (n2w 1:word 64)) with 1 in E.
 unfold fuel. rewrite (numeric _ _ _ A). destruct (w2n w=?1);[reflexivity|].
 injection E as E;subst;discriminate B.
Qed.
Definition gain b n t := small qhat b t /\ fuel t<n.
Lemma reset b s z : small qhat b s -> gain b (1+z) (set_var again (V (W 0)) s).
Proof.
 intros Q;split;[apply fresh;[discriminate|assumption]|]. unfold fuel.
 rewrite (numeric _ _ _ (WordData.local _ _ _)),natural by lia.
 change (0<1+z);lia.
Qed.
Lemma pays b s e x y (w:word 64) : has qhat w s -> w2n w<=b ->
 cert s (adjust e x y) 0 (gain b (1+w2n w)) any.
Proof.
 intros A L. assert (H:small qhat b s) by (exists w;auto).
 unfold adjust. eapply write_local;[exact (lit_ok s 0)|].
 apply split_if;[intros|intros;apply Contract.skip,reset;exact H].
 apply split_if;[intros v B K|intros;apply Contract.skip,reset;exact H].
 assert (Q:has qhat w (set_var again (V (W 0)) s)) by (apply fresh_scope;[discriminate|exact A]).
 pose proof (positive _ _ _ _ Q B K) as P.
 eapply write_local;[eapply WordData.sub;[exact Q|apply lit_ok]|].
 apply assign_checked. intros a C. eapply Invoke.assign;[apply lit_ok|].
 pose proof (ReachGuard.retreat false w P) as D.
 change (w2n (word_sub w (n2w 1))+1=w2n w) in D.
 split.
 - apply fresh;[discriminate|]. apply fresh;[discriminate|].
   exists (word_sub w (W 1));split;[apply WordData.local|unfold W;lia].
 - cbn [set_kvar];unfold fuel. rewrite (numeric _ _ _ (WordData.local _ _ _)),natural by lia.
   rewrite (numeric _ _ (word_sub w (W 1))) by (do 2 (apply fresh_scope;[discriminate|]);apply WordData.local).
   unfold W. rewrite N.eqb_refl. lia.
Qed.
Theorem limited b e x y : under (small qhat b) (While reduce (adjust e x y)) (1+b).
Proof.
 replace (1+b) with ((1+b)*(1+0)) by lia.
 apply (rank_under _ _ _ fuel).
 - intros s (w&A&L);unfold fuel. rewrite (numeric _ _ _ A). destruct (number again s=?1);lia.
 - intros s H G;rewrite (enabled_fuel _ G);lia.
 - intros s r t (w&A&L) G E R. rewrite (enabled_fuel _ G),(numeric _ _ _ A).
   pose proof (proj2 (pays b (dec_clock s) e x y w A L _ _ E)) as K.
   destruct r as [[]|];try contradiction;exact K.
 - apply from_cost;apply (charge_sound installed _ none_ok). reflexivity.
Qed.
