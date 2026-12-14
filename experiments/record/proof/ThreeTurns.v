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
From Candidate.Round Require Import Mapped Charge Buffers Progress Affine WordData Under HeaderRange Contract Invoke Iteration Cyclic DigitHead Correction.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (a w:word 64).
Definition tall s := exists w,has vtop w s /\ high w.
Definition score r := if r<?2^31 then 3 else if r<?2^32 then 2 else 1.
Definition rank s := if number again s=?1 then score (number rhat s) else 0.
Lemma limits n : 1<=score n<=3.
Proof. unfold score;destruct (n<?2^31),(n<?2^32);lia. Qed.
Lemma dec r z : r<2^32 -> 2^31<=z<2^32 -> score (r+z)<score r.
Proof.
 intros A B. unfold score.
 destruct (r+z<?2^31) eqn:E;[apply N.ltb_lt in E;lia|].
 destruct (r+z<?2^32) eqn:F,(r<?2^31) eqn:G,(r<?2^32) eqn:T;
 (apply N.ltb_lt in F || apply N.ltb_ge in F); (apply N.ltb_lt in G || apply N.ltb_ge in G); (apply N.ltb_lt in T || apply N.ltb_ge in T);lia.
Qed.
Lemma on s : enabled reduce s -> rank s=score (number rhat s).
Proof.
 intros G. pose proof (enabled_fuel _ G) as H;unfold fuel in H;unfold rank.
 destruct (number again s=?1);[reflexivity|lia].
Qed.
Definition guard := Cmp Lower (ref rhat) (lit 4294967296).
Definition plusTop := Op Add [ref rhat;ref vtop].
Definition gain n t := rank t<score n.
Lemma guard_range s w : gives (set_var again (V (W 0)) s) guard w -> w<>n2w 0 ->
 exists z,has rhat z s /\ w2n z<2^32.
Proof.
 intros A K. unfold gives in A. cbn [guard eval ref lit set_var set_locals locals] in A.
 rewrite FLOOKUP_UPDATE in A;destruct (decide _) as [X|];[discriminate X|].
 destruct (FLOOKUP (locals s) rhat) as [[[z]| | ]|] eqn:H;try discriminate A.
 exists z;split;[exact H|].
 change (Some (ValWord (if word_cmp Lower z (W 4294967296) then n2w 1 else n2w 0))=Some (V w)) in A.
 cbn [word_cmp] in A. rewrite word_lo_w2n,natural in A by lia.
 destruct (w2n z<?4294967296) eqn:T;[apply N.ltb_lt;exact T|injection A as A;congruence].
Qed.
Lemma off s n : gain n (set_var again (V (W 0)) s).
Proof.
 unfold gain,rank. rewrite (numeric _ _ _ (WordData.local _ _ _)),natural by lia.
 change (0<score n);pose proof (limits n);lia.
Qed.
Lemma adjust_ok s w x : has vtop w s -> high w ->
 cert s (adjust guard x plusTop) 0 (gain (number rhat s)) any.
Proof.
 intros A L. unfold adjust. eapply write_local;[exact (lit_ok s 0)|].
 apply split_if;[intros z B K|intros;apply Contract.skip,off].
 destruct (guard_range _ _ B K) as (r&R&D).
 apply split_if;[intros|intros;apply Contract.skip,off].
 apply assign_checked. intros v GH. eapply (write_local _ _ _ (V (W (w2n r+w2n w)))).
 - unfold plusTop. apply add_n;apply as_n;apply WordData.var;
   do 2 (apply fresh_scope;[discriminate|]);assumption.
 - eapply Invoke.assign;[apply lit_ok|].
   cbn [set_kvar];unfold gain,rank.
   rewrite (numeric _ _ _ (WordData.local _ _ _)),natural by lia.
   rewrite (numeric _ _ (W (w2n r+w2n w))) by (apply fresh_scope;[discriminate|apply WordData.local]).
   rewrite (numeric _ _ _ R),natural by (unfold high in L;lia).
   apply dec;assumption.
Qed.
Lemma keep s r t p : motion unitUp vtop p=Some false ->
 tall s -> evaluate (p,s)=(r,t) -> stays r -> tall t.
Proof.
 intros M (w&A&L) E R. exists w;split;[|assumption].
 exact (proj2 (MotionProof.sound _ _ _ _ M _ _ _ _ A E
   ltac:(destruct r as [[]|];try contradiction;exact I))).
Qed.
Theorem cost x : under tall (While reduce (adjust guard x plusTop)) 3.
Proof.
 change (under tall (While reduce (adjust guard x plusTop)) (3*(1+0))).
 apply (rank_under _ _ _ rank).
 - intros s H;unfold rank. destruct (number again s=?1);[apply limits|lia].
 - intros s H G;rewrite (on _ G);pose proof (limits (number rhat s));lia.
 - intros s r t H G E R. split;[eapply (keep (dec_clock s));[|exact H|exact E|exact R];reflexivity|].
   destruct H as (w&A&L). rewrite (on _ G).
   pose proof (proj2 (adjust_ok (dec_clock s) w x A L _ _ E)) as K.
   destruct r as [[]|];try contradiction;exact K.
 - apply from_cost;apply (charge_sound installed _ none_ok). reflexivity.
Qed.
