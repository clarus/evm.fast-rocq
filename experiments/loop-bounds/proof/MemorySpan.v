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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow Triple NormalBits .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameCode FrameFields FrameCall PaintLoop PaintCode PaintWord PaintEffect LowerWrite Terminal Normally .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).

Import asm panLang WordData FrameFields FrameCall PaintCode PaintLoop.
Implicit Types (base:word 64) (width len i j k n:N).
Import PaintCode WordData LoopCases FrameFields.
Implicit Types (wide:bool) (ks:list N).

Lemma written a n i j wide s r t:proper s->keep a n i s->
 run (poke false wide j) s r t->r=None /\ locals t=locals s /\ Mapped.mapped (plus a (i+j)).
Proof.
 intros P A [E H]. pose proof (PaintCode.ptr _ _ _ _ j A) as D. unfold WordData.gives,V in D.
 destruct wide;unfold poke in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;rewrite D in E;
 cbn [eval lit flatten mem_stores ValWord] in E.
 - unfold mem_store in E;destruct (classical_dec _) as [X|];[|reject E].
   injection E as <- <-;split;[reflexivity|split;[reflexivity|exact (word_mapped _ _ P X)]].
 - unfold mem_store_byte in E;destruct (memory s (byte_align _)), (classical_dec _) as [X|];[|reject E].
   injection E as <- <-;split;[reflexivity|split;[reflexivity|exact (byte_mapped _ _ P X)]].
Qed.
Lemma after wide ks k a n i s r t :proper s->keep a n i s->
 run (step false wide ks k) s r t->r=None /\ keep a n (i+k) t.
Proof.
 revert s. induction ks as [|j ks IH];intros s P A E.
 - destruct A as [D [L X]].
   destruct (LoopCases.set _ _ _ _ _ _ (add_n _ _ _ _ _ (var _ _ _ X) (lit_ok s k)) E) as [-> ->].
   split;[reflexivity|]. split;[apply FrameFields.other;[discriminate|exact D]|].
   split;[apply FrameFields.other;[discriminate|exact L]|apply WordData.local].
 - destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)].
   + contradiction (W (proj1 (written _ _ _ j wide _ _ _ P A Y))).
   + destruct (written _ _ _ j wide _ _ _ P A Y) as [_ [X _]].
     exact (IH _ (outcome_ok _ _ _ _ P Y) (follows _ _ _ _ _ A X) F).
Qed.
Lemma start wide ks k s a n i r t :proper s->keep a n i s->
 run (step false wide (0::ks) k) s r t->mapped (plus a i).
Proof.
 intros P A E. destruct (Unpack.separate _ _ _ _ _ E) as [[W Y]|(u&Y&F)];
 pose proof (proj2 (proj2 (written _ _ _ 0 wide _ _ _ P A Y))) as X;rewrite N.add_0_r in X;exact X.
Qed.
Definition upper:=Mapped.hi+64.
Lemma bound wide ks k s a n i r t :2<=k<=32->w2n a<2^40->n<2^64->i<=Mapped.hi+32->
 proper s->keep a n i s->run (pass false wide (0::ks) k) s r t->n<upper.
Proof.
 intros K B N0. remember (upper-i) as m0 eqn:J;revert i s J.
 induction m0 as [m0 IH] using (well_founded_induction N.lt_wf_0).
 intros i s J X P A E. unfold upper in *.
 destruct (n<?Mapped.hi+64) eqn:T;[apply N.ltb_lt,T|apply N.ltb_ge in T].
 assert (S:Contract.test s (cond k) true).
 { unfold cond. destruct (k=?1) eqn:H;[apply N.eqb_eq in H;lia|].
   destruct A as [_ [Y I]]. replace true with (i+k<=?n) by (apply N.leb_le;lia).
   apply WordData.atleast;[exact Y|apply add_n;[exact I|apply lit_ok]|lia|unfold Mapped.hi in X;lia]. }
 destruct (LoopCases.enter _ _ _ _ _ S E) as (z&u&D&Y).
 pose proof (start wide ks k (dec_clock s) _ _ _ _ _ P A D) as L. unfold mapped in L.
 rewrite Cyclic.small_add in L by (unfold Mapped.hi in X;lia).
 destruct (after wide (0::ks) k _ _ _ (dec_clock s) _ _ P A D) as [-> R].
 exact (IH (Mapped.hi+64-(i+k)) ltac:(lia) (i+k) u eq_refl ltac:(lia) (outcome_ok _ (dec_clock s) _ _ P D) R Y).
Qed.

Lemma size s a n r t:proper s->has PaintCode.dst a s->has PaintCode.lim (W n) s->w2n a<2^40->n<2^64->
 run (PaintCode.body false) s r t->n<upper.
Proof.
 intros P A B C D E. destruct (LoopCases.scope _ _ _ _ _ _ _ _ (lit_ok s 0) E) as (u&F&->).
 set (g:=set_var PaintCode.ix (V (W 0)) s) in *.
 assert (I:keep a n 0 g).
 { unfold g,keep;split;[apply FrameFields.other;[discriminate|exact A]|].
   split;[apply FrameFields.other;[discriminate|exact B]|apply WordData.local]. }
 destruct (Unpack.separate _ _ _ _ _ F) as [[W Y]|(h&Y&J)];
 destruct (FrameFields.fork _ _ _ _ _ _ Y) as (w&_&U);destruct (negb _).
 - destruct (Unpack.separate _ _ _ _ _ U) as [[_ H]|(v&H&_)];
   exact (bound true [8;16;24] 32 g a n 0 _ _ ltac:(lia) C D ltac:(lia) P I H).
 - contradiction (W (proj1 (LoopCases.skip _ _ _ U))).
 - destruct (Unpack.separate _ _ _ _ _ U) as [[_ H]|(v&H&_)];
   exact (bound true [8;16;24] 32 g a n 0 _ _ ltac:(lia) C D ltac:(lia) P I H).
 - destruct (LoopCases.skip _ _ _ U) as [_ ->].
   destruct (Unpack.separate _ _ _ _ _ J) as [[_ H]|(v&H&_)];
   exact (bound false [1;2;3;4;5;6;7] 8 g a n 0 _ _ ltac:(lia) C D ltac:(lia) P I H).
Qed.
Theorem limited s a n r t:proper s->w2n a<2^40->n<2^64->
 from s (strlit "memzero") [V a;V (W n)] r t->n<upper.
Proof.
 intros C A B (p&l&ret0&L&E&T). unfold lookup_code in L;rewrite code_memzero in L.
 cbn [binding guestFn_memzero] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as P I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (size u a n _ _ C eq_refl eq_refl A B E) end.
Qed.
