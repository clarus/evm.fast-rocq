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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Buffers WordData Contract Under Iteration CopySpan BufferPhases.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition gap s := forall (w z:word 64),has ix w s -> has lim z s -> w2n z-w2n w<=7.
Lemma short s w : eval s (chunk 8)=Some (ValWord w) ->
 negb (bool_decide (w=n2w 0))=false -> gap s.
Proof.
 intros A B x y I N.
 destruct (N.le_gt_cases (w2n x+8) (w2n y)) as [L|];[|lia].
 assert (P:pos s (w2n x) (w2n y)).
 { unfold pos;rewrite !n2w_w2n;split;assumption. }
 rewrite (CopySpan.chunk_true _ _ _ _ P L (word_span y)) in A.
 injection A as A;subst w;discriminate B.
Qed.
Lemma finished p s t : motion unitUp lim p=Some false ->
 evaluate (While (chunk 8) p,s)=(None,t) -> gap t.
Proof.
 intros M E. remember (clock s) as k eqn:J;revert s J E.
 induction k as [k IH] using (well_founded_induction N.lt_wf_0).
 intros s J E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s (chunk 8)) as [[[w]| | ]|] eqn:G;try discriminate E.
 destruct (negb _) eqn:T;[|injection E as U;subst t;exact (short _ _ G T)].
 destruct (clock s=?0) eqn:B;[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,dec_clock s)) as [r u] eqn:F.
 destruct (BufferPhases.length _ _ _ G) as [v V0].
 pose proof (proj1 (MotionProof.sound _ _ _ _ M _ (dec_clock s) _ _ V0 F
  ltac:(destruct r as [[]|];try discriminate E;exact I))) as U;subst r.
 pose proof (evaluate_clock _ _ _ _ F) as A;cbn [clock dec_clock set_clock] in A.
 apply N.eqb_neq in B;exact (IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Definition rank s := N.min 7 (number lim s-number ix s).
Lemma bound_tail p : motion unitUp ix p=Some true -> motion unitUp lim p=Some false ->
 charge emptyTable p=Some 0 -> under gap (While Body.remains p) 7.
Proof.
 intros M U H. apply (rank_under _ _ _ rank 7 0).
 - intros s _;apply N.le_min_l.
 - intros s K G;destruct (ReachGuard.test false _ _ _ G) as (w&z&I&N&L).
   change (w2n w<w2n z) in L. change (has ix w s) in I. change (has lim z s) in N.
   unfold rank;rewrite (numeric _ _ _ N),(numeric _ _ _ I);lia.
 - intros s r t K G E R. destruct (ReachGuard.test false _ _ _ G) as (w&z&I&N&L).
   change (has ix w s) in I. change (has lim z s) in N.
   specialize (K _ _ I N). pose proof (ReachGuard.span false z) as Z.
   pose proof (ReachGuard.advance false w ltac:(lia)) as B.
   change (w2n (word_add w (W 1))=w2n w+1) in B. change (w2n w<w2n z) in L.
   assert (T:Motion.returns r) by (destruct r as [[]|];try contradiction;exact Logic.I).
   pose proof (proj2 (MotionProof.sound _ _ _ _ M _ (dec_clock s) _ _ I E T)) as A.
   change (has ix (word_add w (W 1)) t) in A.
   pose proof (proj2 (MotionProof.sound _ _ _ _ U _ (dec_clock s) _ _ N E T)) as D.
   change (has lim z t) in D. split.
   + intros x y X Y. unfold has in A,D,X,Y;rewrite A in X;rewrite D in Y;injection X as X;injection Y as Y;subst x y;lia.
   + unfold rank;rewrite (numeric _ _ _ N),(numeric _ _ _ I),(numeric _ _ _ A),(numeric _ _ _ D);lia.
 - apply from_cost;exact (charge_sound installed _ none_ok _ _ H).
Qed.
Lemma join a p q b : charge_to a p -> under gap q b ->
 (forall s t,evaluate (p,s)=(None,t)->gap t) ->
 under (fun _=>True) (Seq p q) (slots 8+b).
Proof.
 intros P B H s C _. rewrite evaluate_unfold;cbn [evaluate_body];rewrite fix_clock_evaluate.
 destruct (evaluate (p,s)) as [r t] eqn:E.
 pose proof (proj1 (P _ _ _ C E)) as X.
 assert (Y:left a s<=slots 8) by (apply room_cap;lia).
 destruct r;[cbn [snd];lia|].
 specialize (B t (proper_end _ _ _ _ E C) (H _ _ E));lia.
Qed.
