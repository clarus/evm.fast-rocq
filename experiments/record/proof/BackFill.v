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
From Candidate.Round Require Import Mapped Charge Buffers Progress Affine Access WordData Under Contract Invoke Iteration Cyclic RecordIO Carried AtZero NormalBits ShiftMask DigitBounds DigitFlow DigitMemory DigitState DigitHead.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (a w:word 64).
Definition guard := Cmp Lower (lit 0) (ref ix).
Definition down := Assign Local ix (Op Sub [ref ix;lit 1]).
Definition body x e := Seq (Store (at_i x) e) down.
Definition fill x e := While guard (body x e).
Definition index k s := exists i,has ix (W i) s /\ i<=k.
Lemma below s i : has ix (W i) s -> i<2^64 -> enabled guard s -> 0<i.
Proof.
 intros A L G;destruct (ReachGuard.test false _ _ _ G) as [v [z [V0 [Z P]]]].
 change (has ix z s) in Z. unfold has in Z,A;rewrite A in Z;injection Z as X;subst z.
 change (w2n v<w2n (W i)) in P;rewrite natural in P by lia;lia.
Qed.
Lemma after s t x e a base i : has x (plus a base) s -> has ix (W i) s -> 0<i<2^64 ->
 scalar e -> evaluate (body x e,s)=(None,t) ->
 exists w,gives s e w /\ t=set_var ix (V (W (i-1)))
  (RecordIO.written s (plus a (base+i*8)) w).
Proof.
 intros X I L S E. destruct (AtZero.join _ _ _ _ E) as [u [F G]].
 destruct (scalar_write _ _ _ _ _ (address s a i base (ref x) (ref ix) X I) S F) as [w [Y ->]].
 exists w;split;[exact Y|]. eapply assigned;[|exact G]. apply sub_n;[exact I|apply lit_ok|lia|lia].
Qed.
Definition protected a base x i b w s := has x (plus a base) s /\ index i s /\ saved a b w s.
Lemma preserve a base x i b w e :
 x<>ix -> i<2^64 -> base+i*8<b -> b<2^64 -> scalar e ->
 normal (protected a base x i b w) (fill x e) (protected a base x i b w).
Proof.
 intros D L B H S. unfold fill. eapply (DigitFlow.loop _ _ _ MinusOne ix).
 - reflexivity.
 - intros s [_ [(j&Y&J) _]] _;exists (W j);exact Y.
 - intros s t C [X [(j&Y&J) Z]] G E. pose proof (below _ _ Y ltac:(lia) G).
   destruct (after (dec_clock s) t x e a base j X Y ltac:(lia) S E) as (z&_&->).
   split;[apply fresh_scope;[congruence|exact X]|]. split;[exists (j-1);split;[apply WordData.local|lia]|].
   apply DigitMemory.after;[lia|assumption|lia|exact Z].
Qed.
Lemma cost x e k : k<2^64 -> under (index k) (fill x e) k.
Proof.
 intros L. change (under (index k) (fill x e) (k*(1+0))) || rewrite <- (N.mul_1_r k) at 2.
 apply (DigitBounds.counted _ _ _ (Fall false ix (lit 0)) k 0);[reflexivity| | | |].
 - intros s (i&A&B). cbn [Credits.credit]. rewrite (value_has _ _ _ _ A).
   cbn [ReachGuard.index]. rewrite natural by lia;lia.
 - intros s H;exact H.
 - intros s r t (i&A&B) G E R. pose proof (below _ _ A ltac:(lia) G).
   pose proof (proj2 (MotionProof.sound MinusOne ix (body x e) true eq_refl (W i)
    (dec_clock s) r t A E ltac:(destruct r as [[]|];try contradiction;exact I))) as U.
   exists (i-1);split;[rewrite <- minus_n by lia;exact U|lia].
 - apply forget,from_cost;apply (charge_sound installed _ none_ok);reflexivity.
Qed.
Lemma first s t a n d j y : proper s -> 2<=n<=8 ->
 has vn (plus a 144) s -> has vp (plus a 560) s -> has ix (W (n-1)) s ->
 has ShiftMask.count (W j) s -> tight d j 1 -> saved a (top n) (W d) s ->
 evaluate (fill vn (mix (at_i vp) y),s)=(None,t) ->
 exists w,high w /\ saved a (dest n) w t.
Proof.
 intros C L X V0 I S T D E.
 unfold fill in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 assert (G:Contract.test s guard true).
 { pose proof (lower s (lit 0) (ref ix) 0 (n-1) eq_refl I ltac:(lia) ltac:(lia)) as K.
   rewrite (proj2 (N.ltb_lt 0 (n-1)) ltac:(lia)) in K;exact K. }
 unfold Contract.test in G;rewrite G in E.
 change (match clock s=?0 with true=>(Some panSem.TimeOut,empty_locals s) | false=>
   let '(r,u):=fix_clock (dec_clock s) (evaluate (body vn (mix (at_i vp) y),dec_clock s)) in
   match r with Some panSem.Break=>(None,u)|None|Some panSem.Continue=>evaluate (fill vn (mix (at_i vp) y),u)|_=>(r,u) end end=(None,t)) in E.
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (body _ _,_)) as [r u] eqn:F.
 assert (R:Motion.returns r) by (destruct r as [[]|];try discriminate E;exact Logic.I).
 pose proof (proj1 (MotionProof.sound MinusOne ix (body vn (mix (at_i vp) y)) true eq_refl (W (n-1)) (dec_clock s) r u I F R)) as U.
 subst r. pose proof (proper_end _ _ _ _ F C) as P.
 assert (K:scalar (mix (at_i vp) y)) by (intros ? ?;apply operator).
 destruct (after (dec_clock s) _ _ _ a 144 (n-1) X I ltac:(lia) K F) as [w [W0 W1]].
 destruct (mixture (dec_clock s) a n d j _ _ V0 I S T D W0) as [z [Z H]]. injection Z as Z;subst z.
 exists w;split;[exact H|].
 assert (Y:protected a 144 vn (n-1-1) (dest n) w u).
 { rewrite W1. split;[apply fresh_scope;[discriminate|exact X]|split;[exists (n-1-1);split;[apply WordData.local|reflexivity]|apply here]]. }
 exact (proj2 (proj2 (preserve a 144 vn (n-1-1) (dest n) w _ ltac:(discriminate) ltac:(lia)
   ltac:(unfold dest;lia) ltac:(unfold dest;lia) K _ _ P Y E))).
Qed.
