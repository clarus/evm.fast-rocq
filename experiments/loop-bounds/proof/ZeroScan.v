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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import asm panLang WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
Definition src := strlit "p".
Definition lim := strlit "n".
Definition ix := strlit "i".
Definition cond := Cmp Lower (ref ix) (ref lim).
Definition probe := LoadByte (Op Add [ref src;ref ix]).
Definition branch := If (Cmp NotEqual probe (lit 0)) (panLang.Return (lit 0)) Skip.
Definition step := Seq branch (Assign Local ix (Op Add [ref ix;lit 1])).
Definition position a i s := has src a s /\ has lim (W 32) s /\ has ix (W i) s.
Lemma inspect a i s r t : position a i s -> run branch s r t ->
 t=s /\ r=None /\ octet (memory s) (be s) (plus a i)=W 0 \/
 r=Some (panSem.Return (V (W 0))) /\ memory t=memory s /\ octet (memory s) (be s) (plus a i)<>W 0.
Proof.
 intros (P&N1&I) H.
 assert (D:exists v,eval s probe=Some v).
 { destruct H as [E R];unfold branch in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
   destruct (eval s probe) eqn:F;[eauto|]. cbn [eval] in E;rewrite F in E;reject E. }
 destruct D as [v H0]. unfold probe in H0.
 pose proof (loaded s _ (plus a i) _ (WordData.add _ _ _ _ _ (var _ _ _ P) (var _ _ _ I)) H0) as E.
 subst v. set (w:=octet (memory s) (be s) (plus a i)) in *.
 pose proof (WordData.compare s NotEqual probe _ w _ H0 (lit_ok s 0)) as B.
 change (Contract.test s (Cmp NotEqual probe (lit 0)) (negb (bool_decide (w=W 0)))) in B.
 unfold branch in H. pose proof (choice _ _ _ _ _ _ _ B H) as L.
 destruct (bool_decide _) eqn:T.
 - apply bool_decide_spec in T;destruct (skip _ _ _ L);auto.
 - assert (Z:w<>W 0) by (intro D;assert (bool_decide (w=W 0)=true) by (apply bool_decide_spec;exact D);congruence). destruct (ret _ _ _ _ _ (lit_ok s 0) L) as [-> ->].
   right;repeat split;assumption.
Qed.

Definition outcome a s r t := memory t=memory s /\
 ((r=None /\ clear (memory s) (be s) a 32) \/
 (r=Some (panSem.Return (V (W 0))) /\ ~clear (memory s) (be s) a 32)).
Lemma walk a i s r t : i<=32->position a i s->clear (memory s) (be s) a i->
 run (While cond step) s r t->outcome a s r t.
Proof.
 remember (32-i) as k eqn:J;revert i s J.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros i s J H P C E. destruct P as (A&B&D).
 pose proof (WordData.lower s (ref ix) (ref lim) i 32 D B ltac:(lia) ltac:(lia)) as K.
 fold cond in K. destruct (i<?32) eqn:L.
 - apply N.ltb_lt in L.
   destruct (LoopCases.enter _ _ _ _ _ K E) as (z&u&F&Y).
   destruct (Unpack.separate _ _ _ _ _ F) as [[W M]|(h&M&G)].
   + destruct (inspect a i (dec_clock s) z u (conj A (conj B D)) M) as [(_&X&_)|(->&X&Z)];[contradiction|].
     destruct Y as [-> ->]. split;[exact X|]. right;split;[reflexivity|].
     exact (ByteView.fail _ _ _ i 32 L Z).
   + destruct (inspect a i (dec_clock s) None h (conj A (conj B D)) M) as [(U&_&Z)|(X&_)];[|discriminate].
     subst h. pose proof (add_n (dec_clock s) (ref ix) _ _ _ D (lit_ok _ 1)) as V.
     destruct (LoopCases.set _ _ _ _ _ _ V G) as [-> ->].
     set (u:=set_var ix (WordData.V (W (i+1))) (dec_clock s)) in *.
     assert (R:position a (i+1) u).
     { unfold u,position. split;[apply fresh_scope;[discriminate|exact A]|].
       split;[apply fresh_scope;[discriminate|exact B]|apply WordData.local]. }
     exact (IH (32-(i+1)) ltac:(lia) (i+1) u eq_refl ltac:(lia) R (extend _ _ _ _ C Z) Y).
 - apply N.ltb_ge in L. assert (i=32) by lia;subst i.
   destruct (LoopCases.leave _ _ _ _ _ K E) as [-> ->];unfold outcome;auto.
Qed.

Definition checked a s r t := memory t=memory s /\
 ((r=Some (panSem.Return (V (W 1))) /\ clear (memory s) (be s) a 32) \/
 (r=Some (panSem.Return (V (W 0))) /\ ~clear (memory s) (be s) a 32)).
Lemma body_correct a s r t : has src a s->has lim (W 32) s->
 run (routine guestFn_is_zero_bytes) s r t->checked a s r t.
Proof.
 intros P L E.
 change (run (Dec ix One (lit 0) (Seq (While cond step) (panLang.Return (lit 1)))) s r t) in E.
 destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) E) as (u&F&->).
 set (m:=set_var ix (V (W 0)) s) in *.
 assert (A:position a 0 m).
 { unfold position,m;split;[apply fresh_scope;[discriminate|exact P]|].
   split;[apply fresh_scope;[discriminate|exact L]|apply WordData.local]. }
 destruct (Unpack.separate _ _ _ _ _ F) as [[W M]|(h&M&G)].
 - destruct (walk a 0 m _ _ ltac:(lia) A (clear_empty _ _ _) M) as [Y [[Z _]|B]];[contradiction|].
   split;[exact Y|right;exact B].
 - destruct (walk a 0 m _ _ ltac:(lia) A (clear_empty _ _ _) M) as [Y [[_ B]|[B _]]];[|discriminate].
   destruct (ret _ _ _ _ _ (lit_ok h 1) G) as [-> ->]. split;[exact Y|left;split;[reflexivity|exact B]].
Qed.
Theorem spec a s r t :
 from s (strlit "is_zero_bytes") [V a;V (W 32)] r t->checked a s r t.
Proof.
 intros (p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_is_zero_bytes in L.
 cbn [binding guestFn_is_zero_bytes] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as P I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (body_correct a u _ _ eq_refl eq_refl E) end.
Qed.
