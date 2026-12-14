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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration Guards Affine Access RlpRead HeaderReturn Catch MoreCode CheckCode Static SliceScan Branches OnlyList Strings Buffers.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition it := strlit "it".
Definition flag := Cmp NotEqual (RField 0 (ref it)) (lit 0).
Lemma discard s t xs e x p v :
 evaluate (Seq (If flag (Raise e x) Skip) p,set_var it (panSem.RStruct (V (W 1)::xs)) s)
  <> (Some (panSem.Return v),t).
Proof.
 intros E; rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 assert (A:Contract.test (set_var it (panSem.RStruct (V (W 1)::xs)) s) flag true).
 { unfold Contract.test;cbn [flag ref lit eval set_var set_locals locals].
   rewrite FLOOKUP_UPDATE. destruct (decide _);[|contradiction]. rewrite (proj2 (N.ltb_lt 0 (list.LENGTH (V (W 1)::xs))) ltac:(cbn [list.LENGTH];lia));reflexivity. }
 unfold Contract.test in A;rewrite A in E.
 set (m:=set_var it (panSem.RStruct (V (W 1)::xs)) s) in *.
 change ((let '(r,u):= evaluate (Raise e x,m) in match r with None=>evaluate (p,u)|_=>(r,u) end)=(Some (panSem.Return v),t)) in E.
 rewrite (evaluate_unfold (Raise _ _)) in E.
 cbn [evaluate_body] in E.
 destruct (FLOOKUP (eshapes m) e),(eval m x);try discriminate E. destruct (_ && _)%bool in E;discriminate E.
Qed.
Lemma after s t v sh p xs :
 proper s -> bound p 0 ->
 (forall u t ys v,evaluate (p,set_var it (panSem.RStruct (V (W 1)::ys)) u)<>(Some (panSem.Return v),t)) ->
 evaluate (DecCall it sh Strings.item xs p,s)=(Some (panSem.Return v),t) ->
 clock s<=12+clock t.
Proof.
 intros C B D E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|discriminate E].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|discriminate E].
 destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a| | ]|] u] eqn:F;try discriminate E.
 destruct (_ && _)%bool;[|discriminate E].
 destruct (evaluate (p,_)) as [r y] eqn:G;injection E as R T;subst r t.
 destruct (Strings.charged _ _ _ _ _ _ _ C L F) as [(ys&->)|H].
 - exfalso;exact (D _ _ _ _ G).
 - specialize (B (set_var it a (set_locals (locals s) u)) (proper_end _ _ _ _ F C)).
   rewrite G in B;cbn [clock set_locals set_var snd] in *;lia.
Qed.
Definition name := strlit "tx_fixed_bytes".
Theorem fast s t v : proper s ->
 evaluate (routine guestFn_tx_fixed_bytes,s)=(Some (panSem.Return v),t) -> clock s<=12+clock t.
Proof.
 intros C E. cbn [routine guestFn_tx_fixed_bytes body] in E.
 eapply after;[exact C| | |exact E].
 - apply from_cost. apply (charge_sound installed _ none_ok);reflexivity.
 - intros;apply discard.
Qed.
Lemma called x sh p xs s t r : proper s -> bound p 33 ->
 evaluate (DecCall x sh name xs p,s)=(r,t) -> stays r -> clock s<=46+clock t.
Proof.
 intros C B E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|injection E as U V;subst;contradiction].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:L;[|injection E as U V;subst;contradiction].
 destruct (clock s=?0);[injection E as U V;subst;contradiction|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a| | ]|] u] eqn:F;try (injection E as U V;subst;contradiction).
 destruct (_ && _)%bool;[|injection E as U V;subst;contradiction].
 destruct (evaluate (p,_)) as [z y] eqn:G;injection E as U V0;subst r t.
 specialize (B (set_var x a (set_locals (locals s) u)) (proper_end _ _ _ _ F C)).
 rewrite G in B;cbn [clock set_locals set_var snd] in *.
 rewrite (proj1 C) in L;unfold lookup_code,name in L;rewrite code_tx_fixed_bytes in L.
 cbn [binding guestFn_tx_fixed_bytes] in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as Q T Y;subst.
 match type of F with evaluate (_,?s0)=_=>pose proof (fast s0 _ _ C F) as H end.
 cbn [clock set_locals dec_clock set_clock] in H;lia.
Qed.
