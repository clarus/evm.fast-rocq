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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Halve Estimate Under Sweep RecordWrites Payload.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Definition kind := strlit "kind".
Definition outSlot := pointer roots ix 32.
Definition srcSlot := Op Add [ref (strlit "p");Panop Mul [ref ix;ref (strlit "sz")]].
Definition test n f p :=
 Seq (If (Cmp Equal (ref kind) (lit n)) (Call (Some (None,None)) f [srcSlot;outSlot]) Skip) p.
Definition action :=
 test 0 (strlit "htr_deposit") (test 1 (strlit "htr_wdreq") (test 2 (strlit "htr_cons")
 (test 3 (strlit "htr_bdep") (test 4 (strlit "htr_bexit") (Assign Local ix (inc 1)))))).
Definition hit m p :=
 forall s,proper s -> stores s kind m -> forall r t,evaluate (p,s)=(r,t) -> stays r ->
 reads s outSlot.
Lemma selected m f p : outputCall f -> hit m (test m f p).
Proof.
 intros O s H K r t E R. unfold test in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body ref lit eval] in E.
 unfold stores in K;rewrite K in E. cbn [valN ValWord word_cmp] in E.
 rewrite (proj2 (bool_decide_spec _) eq_refl) in E.
 change ((let '(r',u) := evaluate (Call (Some (None,None)) f [srcSlot;outSlot],s) in
   match r' with None=>evaluate (p,u)|_ => (r',u) end)=(r,t)) in E.
 destruct (evaluate (Call _ _ _,_)) as [[v|] u] eqn:G.
 - injection E as X Z;subst. exact (O _ _ _ H _ _ G R).
 - exact (O _ _ _ H _ _ G I).
Qed.
Lemma passed m n f p : (n2w m:word 64)<>n2w n -> hit m p -> hit m (test n f p).
Proof.
 intros N O s H K r t E R. unfold test in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body ref lit eval] in E.
 unfold stores in K;rewrite K in E. cbn [valN ValWord word_cmp] in E.
 destruct (bool_decide (n2w m=n2w n:>word 64)) eqn:B;
 [apply bool_decide_spec in B;contradiction|].
 change ((let '(r',u) := evaluate (Skip,s) in
   match r' with None=>evaluate (p,u)|_ => (r',u) end)=(r,t)) in E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 exact (O s H K _ _ E R).
Qed.
Lemma hits m : m<=4 -> hit m action.
Proof.
 intros B. assert (L:m=0 \/ m=1 \/ m=2 \/ m=3 \/ m=4) by lia.
 unfold action. destruct L as [-> |[-> |[-> |[-> | ->]]]].
 - apply selected,writes_htr_deposit.
 - apply passed;[discriminate|apply selected,writes_htr_wdreq].
 - do 2 (apply passed;[discriminate|]). apply selected,writes_htr_cons.
 - do 3 (apply passed;[discriminate|]). apply selected,writes_htr_bdep.
 - do 4 (apply passed;[discriminate|]). apply selected,writes_htr_bexit.
Qed.
Definition at_kind m s := stores s kind m.
Definition rank s := 1+room (observed s outSlot) 32.
Lemma moves : shifts action outSlot 32.
Proof. apply point_step;reflexivity. Qed.
Lemma less m s r t : m<=4 -> proper s -> at_kind m s ->
 evaluate (action,dec_clock s)=(r,t) -> stays r ->
 at_kind m t /\ rank t < rank s.
Proof.
 intros M H K E R. split.
 - assert (Z:Motion.returns r) by (destruct r as [[]|];try contradiction;exact I).
   exact (proj2 (MotionProof.sound unitUp kind action false eq_refl (n2w m) (dec_clock s) r t K E Z)).
 - destruct (hits m M (dec_clock s) H K r t E R) as (w&W&L).
   pose proof (moves _ _ W _ _ E R) as V.
   unfold dec_clock in W. rewrite eval_set_clock in W.
   unfold rank,observed. rewrite V,W. cbn [ValWord]. apply N.add_lt_mono_l.
   rewrite after_add;[change (w2n (n2w 32:word 64)) with 32;apply room_drop;[exact L|lia]|].
   change (w2n (n2w 32:word 64)) with 32. unfold mapped,hi in L;unfold last;lia.
Qed.
Definition iteration := 3570265962299.
Lemma action_price : bound action iteration.
Proof. apply (estimate_sound _ leaves_ok). vm_compute;reflexivity. Qed.
Definition requestLoop := While (Cmp Less (ref ix) (ref lim)) action.
Lemma loop_price m : m<=4 ->
 under (at_kind m) requestLoop (slots 32*(1+iteration)).
Proof.
 intros M s C K. refine (rank_under (fun s=>proper s /\ at_kind m s)
   (Cmp Less (ref ix) (ref lim)) action rank (slots 32) iteration _ _ _ action_price s C (conj C K)).
 - intros;apply room_cap;lia.
 - intros;unfold rank;lia.
 - intros u r v [P V] _ E R. destruct (less _ _ _ _ M P V E R) as [A B].
   split;[split;[exact (proper_end _ _ _ _ E P)|exact A]|exact B].
Qed.
