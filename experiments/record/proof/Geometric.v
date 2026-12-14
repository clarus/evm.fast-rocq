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
From Candidate.Round Require Import Mapped Charge Progress Estimate Halve Under Foundation Merkle ChunkStep.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling.
Definition bounded s x b := exists n, stores s x n /\ n<=b.
Definition shape_at s i a := stores s counter i /\ stores s off a /\ stores s width (4^i) /\
  3*a+1=4^i /\ i<=16 /\
  (i=16 -> forall n, n<2^64 -> stores s lim n -> n<a).
Definition grows s := exists i a,shape_at s i a.
Lemma w64 n : n<2^64 -> w2n (n2w n:word 64)=n.
Proof. intro L. rewrite w2n_n2w. change (dimword 64) with (2^64);apply N.mod_small,L. Qed.
Lemma value_at s x n : stores s x n -> n<2^64 -> number x s=n.
Proof.
 intros A B. unfold stores in A. unfold number. rewrite A. apply w64,B.
Qed.
Lemma ceiling i : i<=16 -> 4^i <= 4294967296.
Proof. intros L. change (4^i<=4^16). apply N.pow_le_mono_r;lia. Qed.
Lemma recover s i a : shape_at s i a -> enabled more_chunks s ->
 i<16 /\ exists n,a<n /\ n<2^64 /\ stores s lim n.
Proof.
 intros (I&A&W&P&B&Z) G.
 destruct (ReachGuard.test false (ref off) (ref lim) s G) as (x&y&X&Y&L).
 change (eval s (ref off)=Some (valN a)) in A. rewrite A in X.
 injection X as X;subst x. change (w2n (n2w a:word 64)<w2n y) in L.
 pose proof (ceiling _ B). rewrite w64 in L by lia.
 pose proof (w2n_lt y) as U. change (w2n y<2^64) in U.
 assert (J:stores s lim (w2n y)).
 { unfold stores,valN. rewrite n2w_w2n. exact Y. }
 split;[|exists (w2n y);auto]. destruct (N.eq_dec i 16);[specialize (Z e _ U J);lia|lia].
Qed.
Lemma count_value s i a : shape_at s i a -> number counter s=i.
Proof. intros (A&_&_&_&B&_). exact (value_at _ _ _ A ltac:(lia)). Qed.
Lemma small_count s : grows s -> bounded s counter 16.
Proof. intros (i&a&H&_&_&_&L&_). exists i;auto. Qed.
Lemma new_shape i a n s :
 3*a+1=4^i -> i<16 -> n<2^64 ->
 data s (i+1) (a+4^i) (4^i*4) n -> N.min (4^i) (n-a)<>2^30 ->
 shape_at s (i+1) (a+4^i).
Proof.
 intros P B U (I&A&Z&N) X. unfold shape_at. rewrite N.pow_add_r.
 split;[exact I|]. split;[exact A|]. split;[exact Z|]. split;[lia|]. split;[lia|].
 intros E m M V. assert (L:i=15) by lia;subst i.
 pose proof (value_at _ _ _ N U). pose proof (value_at _ _ _ V M).
 change (N.min 1073741824 (n-a)<>1073741824) in X.
 change (m<a+1073741824). lia.
Qed.
Lemma grow_step x y s r t : proper s -> grows s -> enabled more_chunks s ->
 evaluate (trim x y,dec_clock s)=(r,t) -> Motion.returns r ->
 r=None /\ grows t /\ number counter t=number counter s+1.
Proof.
 intros P (i&a&A) E L R. destruct (recover _ _ _ A E) as [B [n [U [N V]]]].
 pose proof (count_value _ _ _ A) as J.
 destruct A as (W&F&Z&G&Q&_). pose proof (ceiling _ Q).
 destruct (ChunkStep.complete x y i a (4^i) n (dec_clock s) r t P
   (conj W (conj F (conj Z V))) U N ltac:(lia) L R) as (D&K&T).
 pose proof (new_shape _ _ _ _ G B N K T) as O.
 split;[exact D|]. split;[exists (i+1),(a+4^i);exact O|].
 rewrite J. exact (count_value _ _ _ O).
Qed.
Definition chunk_ticks := 1+merklePrice.
Lemma bill x y : bound (trim x y) chunk_ticks.
Proof.
 eapply (estimate_sound _ (insert _ _ _ foundation_ok Merkle.cost)). reflexivity.
Qed.
Definition batch x y := While more_chunks (trim x y).
Lemma batch_price x y : under grows (batch x y) (16*(1+chunk_ticks)).
Proof.
 intros s P G. refine (rank_under (fun s=>proper s /\ grows s) more_chunks (trim x y) (fun s=>16-number counter s) 16 chunk_ticks _ _ _ _ s P (conj P G)); clear s P G;[intros;lia| | |apply bill].
 - intros s [_ (i&a&H)] G. pose proof (proj1 (recover _ _ _ H G)).
   rewrite (count_value _ _ _ H);lia.
 - intros s r t [P H] G E R.
   assert (Y:Motion.returns r) by (destruct r as [[]|];try contradiction;exact I).
   destruct (grow_step _ _ _ _ _ P H G E Y) as (_&K&L).
   split;[split;[exact (proper_end _ _ _ _ E P)|exact K]|].
   destruct H as (i&a&F). pose proof (proj1 (recover _ _ _ F G)).
   rewrite (count_value _ _ _ F) in L |- *. lia.
Qed.
Lemma batch_done x y s t : proper s -> grows s ->
 evaluate (batch x y,s)=(None,t) -> grows t.
Proof.
 remember (clock s) as n eqn:N. revert s N.
 induction n as [n IH] using (well_founded_induction N.lt_wf_0).
 intros s N P H E. unfold batch in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s more_chunks) as [[[w]| | ]|] eqn:A;try discriminate E.
 destruct (negb _) eqn:T;[|injection E as R;subst;exact H].
 destruct (clock s=?0) eqn:B;[discriminate E|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (trim x y,dec_clock s)) as [r u] eqn:Q.
 assert (Y:Motion.returns r) by (destruct r as [[]|];try discriminate E;exact I).
 destruct (grow_step _ _ _ _ _ P H (ex_intro _ w (conj A (conj T B))) Q Y) as [-> [G _]].
 pose proof (evaluate_clock _ _ _ _ Q). cbn [dec_clock clock set_clock] in *.
 apply N.eqb_neq in B. exact (IH (clock u) ltac:(lia) u eq_refl (proper_end _ _ _ _ Q P) G E).
Qed.
Definition limited s := number counter s<=16.
Lemma smaller s : grows s -> limited s.
Proof. intros (i&a&H). unfold limited. rewrite (count_value _ _ _ H). destruct H as (_&_&_&_&A&_);exact A. Qed.
Definition test_k := Cmp NotEqual (ref counter) (lit 0).
Lemma second_guard s : enabled test_k s -> exists w,has counter w s /\ 0<w2n w.
Proof.
 intros (v&A&T&_). cbn [test_k eval ref lit] in A.
 destruct (FLOOKUP _ _) as [[[w]| | ]|] eqn:W;try discriminate A.
 exists w. split;[exact W|]. destruct (N.eq_dec (w2n w) 0) as [Z|Z];[|lia].
 assert (W0:w=n2w 0) by (rewrite <- Z,n2w_w2n;reflexivity).
 subst w. injection A as V;subst v. discriminate T.
Qed.
Lemma second p b : motion MinusOne counter p=Some true -> bound p b ->
 under limited (While test_k p) (16*(1+b)).
Proof.
 intros M A. apply (rank_under _ _ _ (number counter));[intros;assumption| | |exact A].
 - intros s L G. destruct (second_guard _ G) as (w&W&H).
   unfold number,has in *. rewrite W. exact H.
 - intros s r t L G E R. destruct (second_guard _ G) as (w&W&H).
   assert (Y:Motion.returns r) by (destruct r as [[]|];try contradiction;exact I).
   destruct (MotionProof.sound _ _ _ _ M w (dec_clock s) r t W E Y) as [_ B].
   unfold limited,number,has in *. rewrite W in L |- *. rewrite B.
   change (w2n w<=16) in L.
   change (w2n (word_sub w (n2w 1))<=16 /\ w2n (word_sub w (n2w 1))<w2n w).
   rewrite word_sub_w2n;[|rewrite word_ls_w2n;apply N.leb_le];
   change (w2n (n2w 1:word 64)) with 1;lia.
Qed.
Lemma start_sequence p b : under grows p b ->
 bound (Dec counter One (lit 0) (Dec off One (lit 0) (Dec width One (lit 1) p))) b.
Proof.
 intros A s H. rewrite evaluate_unfold;cbn [evaluate_body lit eval].
 destruct (bool_decide _);[|cbn [snd];lia].
 rewrite evaluate_unfold;cbn [evaluate_body lit eval].
 destruct (bool_decide _);[|cbn [snd clock set_locals];lia].
 rewrite evaluate_unfold;cbn [evaluate_body lit eval].
 destruct (bool_decide _);[|cbn [snd clock set_locals];lia].
 match goal with |- context[evaluate (p,?st)] =>
   assert (G:grows st) by (exists 0,0;unfold shape_at;repeat split;try reflexivity;intros;discriminate);
   specialize (A st H G)
 end.
 destruct (evaluate (p,_)); exact A.
Qed.
