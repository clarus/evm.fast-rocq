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
From Candidate.Round Require Import Mapped Charge Affine Access WordData Under Contract Invoke Cyclic RecordIO DigitStore LastDigit Carried AtZero DigitFlow.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
Import panLang WordData.
Implicit Types (a w z:word 64).
Definition saved a i w s := memory s (plus a i)=Word w.
Definition ws := strlit "u256_ws".
Definition anchor a s := FLOOKUP (globals s) ws=Some (V a).
Definition counter x k s := has x (W k) s.
Lemma scalar_write s t e f a : gives s e a -> scalar f ->
 evaluate (Store e f,s)=(None,t) ->
 exists w, gives s f w /\ t=RecordIO.written s a w.
Proof.
 intros A B E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold gives,V,ValWord in A;rewrite A in E. destruct (eval s f) as [v|] eqn:J;[|discriminate E].
 destruct (B _ _ J) as [w ->].
 cbn [ValWord flatten mem_stores] in E. unfold mem_store in E.
 destruct (classical_dec _);[|discriminate E]. injection E as E;subst t;exists w;split;[exact J|reflexivity].
Qed.
Lemma after s a i n w z : i<>n -> i<2^64 -> n<2^64 ->
 saved a i w s -> saved a i w (RecordIO.written s (plus a n) z).
Proof.
 intros D L H A. unfold saved,RecordIO.written;cbn [set_memory memory]. unfold UPDATE.
 destruct (decide _) as [E|];[apply distinct in E;lia|exact A].
Qed.
Lemma here s a i w : saved a i w (RecordIO.written s (plus a i) w).
Proof. unfold saved,RecordIO.written;cbn [set_memory memory];unfold UPDATE;destruct (decide _);congruence. Qed.
Definition cell (e j:exp 64) := Op Add [e;Panop Mul [j;lit 8]].
Lemma address s a i offset x j : gives s x (plus a offset) -> gives s j (W i) ->
 gives s (cell x j) (plus a (offset+i*8)).
Proof. intros A B;rewrite <- Cyclic.append;apply WordData.add;[assumption|apply LastDigit.mul;assumption]. Qed.
Lemma protect s t a x i e f : i<2^64 ->
 gives s e (plus a i) -> scalar f -> evaluate (Store e f,s)=(None,t) ->
 forall w, x<2^64 -> x<>i -> saved a x w s -> saved a x w t.
Proof.
 intros L D S E w U H M. destruct (scalar_write _ _ _ _ _ D S E) as [z [_ ->]].
 apply after;assumption.
Qed.
Definition zeros x k :=
 While (Cmp Lower (ref ix) (lit k))
 (Seq (Store (cell (ref x) (ref ix)) (lit 0)) (Assign Local ix (Op Add [ref ix;lit 1]))).
Definition intact x a base addr w s :=
 has x (plus a base) s /\ anchor a s /\ saved a addr w s.
Lemma fill x a base addr w k : x<>ix -> base+k*8<=addr -> addr<2^64 -> k<2^64 ->
 normal (intact x a base addr w) (zeros x k) (intact x a base addr w).
Proof.
 intros D H L K. unfold zeros. apply (DigitFlow.loop _ _ _ unitUp ix).
 - cbn [motion]. reflexivity.
 - intros s P G. destruct (ReachGuard.test false _ _ _ G) as [v [z [A _]]];exists v;exact A.
 - intros s t C [X [U M]] G E.
   destruct (ReachGuard.test false _ _ _ G) as [v [z [A [B T]]]].
   change (Some (V (W k))=Some (V z)) in B. injection B as B;subst z.
   change (w2n v<w2n (W k)) in T. rewrite natural in T by assumption.
   destruct (AtZero.join _ _ _ _ E) as (u&F&Y).
   pose proof (address (dec_clock s) a (w2n v) base (ref x) (ref ix) X (as_n _ _ _ A)) as Z.
   destruct (scalar_write _ _ _ _ _ Z (scalar_const _) F) as [b [_ ->]].
   rewrite evaluate_unfold in Y;cbn [evaluate_body] in Y.
   destruct (eval _ _) in Y;[|discriminate Y]. destruct (is_valid_value _ _ _ _) in Y;[|discriminate Y].
   injection Y as Y;subst t. split;[apply fresh_scope;[congruence|exact X]|split;[exact U|]].
   apply after;[lia|assumption|lia|exact M].
Qed.
