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
From Candidate.Round Require Import Mapped Charge Buffers Progress Affine WordData Under Contract Invoke Iteration Cyclic Progressive AtZero Carried DigitBounds DigitWindow DigitPrice DigitCall NormalCount ShiftMask DigitFlow DigitMemory DigitState DigitPrepared DigitHead BackFill Normalized TopRead.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (a w:word 64).
Definition abrupt p := forall s t,evaluate (p,s)<>(None,t).
Lemma ret e : abrupt (panLang.Return e).
Proof.
 intros s t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);[destruct (_ <=? _)|];discriminate E.
Qed.
Lemma after p q : abrupt q -> abrupt (Seq p q).
Proof. intros A s t E;destruct (AtZero.join _ _ _ _ E) as [u [_ H]];exact (A _ _ H). Qed.
Lemma dec x sh e p : abrupt p -> abrupt (Dec x sh e p).
Proof.
 intros A s t E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e);[|discriminate E];destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r u] eqn:G;injection E as B D;subst r;exact (A _ _ G).
Qed.
Lemma call x sh f xs p : abrupt p -> abrupt (DecCall x sh f xs p).
Proof. intros A s t E;destruct (Carried.action _ _ _ _ _ _ _ E) as (a&u&v&_&_&_&G);exact (A _ _ G). Qed.
Ltac ends := first [apply ret|apply dec;ends|apply call;ends|apply after;ends].
Definition check := Cmp Equal (ref lim) (lit 1).
Lemma fit m n s : has mm (W m) s -> has lim (W n) s -> n<=m<=8 -> sizes 8 s.
Proof.
 intros M N L;exists (W m),(W n). split;[exact M|]. split;[exact N|].
 split;[rewrite natural;lia|split;[rewrite natural;lia|apply measure;rewrite !natural;lia]].
Qed.
Lemma gate a n m p q b : abrupt p ->
 under (sizes 8) p 272 -> (2<=n<=m->m<=8->under (initial a n m) q b) ->
 under (initial a n m) (Seq (If check p Skip) q) (N.max 272 b).
Proof.
 intros A Y Z s H I. destruct I as (T&V0&M&N&[L K]&U).
 pose proof (WordData.eq_n s (ref lim) (lit 1) n 1 N eq_refl ltac:(lia) ltac:(lia)) as G.
 rewrite evaluate_unfold;cbn [evaluate_body];rewrite fix_clock_evaluate.
 rewrite (evaluate_unfold (If _ _ _));cbn [evaluate_body]. unfold Contract.test in G;unfold check;rewrite G.
 destruct (n=?1) eqn:B.
 - change (clock s<=N.max 272 b+clock (snd (let '(r,u):=evaluate (p,s) in
    match r with Some _ => (r,u) |None=>evaluate (q,u) end))).
   specialize (Y s H (fit _ _ _ M N U)). destruct (evaluate (p,s)) as [[r|] t] eqn:E;
   [cbn [snd] in *;lia|exfalso;exact (A _ _ E)].
 - apply N.eqb_neq in B. rewrite (evaluate_unfold Skip s).
   change (clock s<=N.max 272 b+clock (snd (evaluate (q,s)))).
   specialize (Z ltac:(lia) ltac:(lia) s H (conj T (conj V0 (conj M (conj N (conj (conj L K) U))))));lia.
Qed.
Lemma bind a n m x sh e p b : x<>vp -> x<>mm -> x<>lim ->
 under (initial a n m) p b -> under (initial a n m) (Dec x sh e p) b.
Proof.
 intros V0 U Z B. eapply define_under;[|exact B]. intros s v (A&V1&M&N&H&L) _.
 split;[exact A|]. split;[apply fresh_scope;assumption|split;[apply fresh_scope;assumption|]].
 split;[apply fresh_scope;assumption|split;[exact H|exact L]].
Qed.
Lemma open_frame a n m p b : under (positions a n m) p b ->
 under (initial a n m) (Dec un One (DigitPrepared.start 0) (Dec vn One (DigitPrepared.start 144) p)) b.
Proof.
 intros B. eapply define_under with (Q:=fun s=>initial a n m s /\ has un (plus a 0) s).
 - intros s v (P&X&M&N&H&L) E.
   pose proof (WordData.add s (Var Global ws) _ a _ P (lit_ok s 0)) as D.
   change (eval s (DigitPrepared.start 0)=Some (V (plus a 0))) in D. rewrite D in E;injection E as E;subst v.
   split;[|apply WordData.local]. split;[exact P|]. split;[apply fresh_scope;[discriminate|assumption]|].
   split;[apply fresh_scope;[discriminate|assumption]|split;[apply fresh_scope;[discriminate|assumption]|split;[exact H|assumption]]].
 - eapply define_under;[|exact B].
   intros s v [(P&X&M&N&H&L) U] E.
   pose proof (WordData.add s (Var Global ws) _ a _ P (lit_ok s 144)) as D.
   change (eval s (DigitPrepared.start 144)=Some (V (plus a 144))) in D. rewrite D in E;injection E as E;subst v.
   split;[split;[apply fresh_scope;[discriminate|assumption]|split;[apply WordData.local|]]|].
   + split;apply fresh_scope;solve [discriminate|assumption].
   + split;[apply fresh_scope;[discriminate|assumption]|exact H].
Qed.
