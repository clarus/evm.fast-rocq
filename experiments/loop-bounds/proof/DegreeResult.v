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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO LastDigit.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases ZeroScan FrameCode FrameFields PaintCode PaintLoop PaintEffect Degree CellVars DegreeScan.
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
Implicit Types (m n:StoreMap).
Import FrameFields Quartet Buffer ByteView WordData.
Implicit Types (i j k len high level low count:N) (big:bool).
Import Degree CellVars.
Import DegreeScan Degree CellVars.

Definition answer s a len r := exists level,degree (memory s) (be s) a len level /\
 r=Some (panSem.Return (V (raw level))).
Definition done s a len r t := memory t=memory s /\
 ((r=None /\ degree (memory s) (be s) a len 0) \/ answer s a len r).
Lemma walk a len i s r t : len<=13 ->proper s->position s a i->i<=len->
 above (memory s) (be s) a len i ->run (While cond step) s r t ->done s a len r t.
Proof.
 revert s. induction i as [i IH] using (well_founded_induction N.lt_wf_0).
 intros s B P X H A E.
 pose proof (WordData.lower s _ _ 0 i (lit_ok s 0) (var _ _ _ (proj2 X)) ltac:(lia) ltac:(lia)) as K.
 destruct (0<?i) eqn:L.
 - apply N.ltb_lt in L.
   destruct (LoopCases.enter _ _ _ _ _ K E) as (z&u&F&Y).
   destruct (advance (dec_clock s) a i _ _ P X ltac:(lia) F) as [M [[-> [U D]]|[-> D]]].
   + pose proof (outcome_ok _ (dec_clock s) _ _ P F) as C.
     assert (J:above (memory u) (be u) a len (i-1)).
     { rewrite M,(ByteView.order _ _ _ _ F). intros j T.
       destruct (N.eq_dec j (i-1)) as [-> | ];[exact D|apply A;lia]. }
     pose proof (IH (i-1) ltac:(lia) u B C U ltac:(lia) J Y) as Q0.
     unfold done,answer in Q0. rewrite M,(ByteView.order _ _ _ _ F) in Q0;exact Q0.
   + destruct Y as [-> ->]. split;[exact M|right;exists i;split].
     * split;[exact H|split;[exact A|intros _;exact D]].
     * rewrite previous by lia. reflexivity.
 - apply N.ltb_ge in L. assert (i=0) by lia;subst i.
   destruct (LoopCases.leave _ _ _ _ _ K E) as [-> ->].
   split;[reflexivity|left;split;[reflexivity|split;[lia|split;[exact A|congruence]]]].
Qed.
Definition result s a len r t := memory t=memory s /\ answer s a len r.
Lemma body s a len r t : len<=13->proper s->has src a s->has lim (W len) s->
 run program s r t->result s a len r t.
Proof.
 intros B P A L E. destruct (LoopCases.scope _ _ _ _ _ _ _ _ (var _ _ _ L) E) as (u&F&->).
 set (s0:=set_var ix (V (W len)) s) in *.
 assert (Y:position s0 a len) by (split;[apply FrameFields.other;[discriminate|exact A]|apply WordData.local]).
 assert (Z:above (memory s0) (be s0) a len len) by (intros i H;lia).
 destruct (Unpack.separate _ _ _ _ _ F) as [[W M]|(h&M&G)].
 - destruct (walk _ _ _ s0 _ _ B P Y ltac:(lia) Z M) as [T [[U _]|H]];[contradiction|].
   split;[exact T|exact H].
 - destruct (walk _ _ _ s0 _ _ B P Y ltac:(lia) Z M) as [T [[_ H]|(i&_&U)]];[|discriminate].
   destruct (LoopCases.ret _ _ _ _ _ (WordData.sub _ _ _ _ _ (lit_ok h 0) (lit_ok h 1)) G) as [-> ->].
   split;[exact T|exists 0;split;[exact H|reflexivity]].
Qed.
Theorem spec s a len r t : len<=13->proper s->from s scan [V a;V (W len)] r t->result s a len r t.
Proof.
 intros B P (p&l&ret0&L&E&T). unfold lookup_code,scan in L;rewrite code_fq_poly_deg in L.
 cbn [Witness.binding guestFn_fq_poly_deg] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as U I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 exact (body u a len _ _ B P eq_refl eq_refl E) end.
Qed.
