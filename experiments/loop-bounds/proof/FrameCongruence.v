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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances.
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep FrameStore FrameRefill FrameException FrameChain.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
From Galette.HOL.src.combin Require Import combin.
Import WordData.
Import FrameStore.
Import FrameRefill.
Import FrameException.
Import FrameChain.
Implicit Types (f g:Pair) (fs gs:list Pair).

Definition inside m m1 f :=
 FrameFields.reg m1=FrameFields.reg m /\
 forall w, ~covers f w->mem m1 w=mem m w.
Definition preserved m m1 fs :=
 forall f,In f fs->forall w,covers f w -> mem m1 w=mem m w.
Definition same_links m m1 f :=
 read m1 (cont f) 16=read m (cont f) 16 /\
 read m1 (cont f) 0=read m (cont f) 0 /\
 read m1 (cont f) 8=read m (cont f) 8.
Lemma tail m m1 f fs : distinct (f::fs) -> inside m m1 f -> preserved m m1 fs.
Proof.
 intros D [_ H]. inversion D;subst. intros g A w B. apply H. intro X.
 match goal with F:forall g,In g fs->apart f g |- _=>exact (F g A _ X B) end.
Qed.
Lemma shrink m m1 f fs : preserved m m1 (f::fs) ->preserved m m1 fs.
Proof. intros M g I;apply M;right;exact I. Qed.
Lemma ex m m1 f fs i : preserved m m1 (f::fs)->i<280 ->read m1 (exec f) i=read m (exec f) i.
Proof. intros H A. unfold read. rewrite (H f (or_introl eq_refl) _ (or_introl (ex_intro _ i (conj A eq_refl))));reflexivity. Qed.
Lemma ck m m1 f fs i : preserved m m1 (f::fs)->i<104 ->read m1 (cont f) i=read m (cont f) i.
Proof. intros H A. unfold read. rewrite (H f (or_introl eq_refl) _ (or_intror (ex_intro _ i (conj A eq_refl))));reflexivity. Qed.
Lemma link_eq m m1 f fs : preserved m m1 (f::fs)->same_links m m1 f.
Proof. intro H. repeat split;apply (ck _ _ _ _ _ H);lia. Qed.
Lemma saved m m1 fs : preserved m m1 fs ->total m1 fs=total m fs.
Proof.
 induction fs as [|f fs IH];intros P;[reflexivity|].
 cbn [total]. rewrite (IH (shrink _ _ _ _ P)). unfold weight,flag,awake,gas.
 rewrite (ex _ _ _ _ 64 P),(ex _ _ _ _ 192 P),(ex _ _ _ _ 104 P),(ck _ _ _ _ 32 P) by lia.
 reflexivity.
Qed.
Lemma retain m m1 f fs : same_links m m1 f -> preserved m m1 fs ->
 linked m (f::fs) ->linked m1 (f::fs).
Proof.
 revert f. induction fs as [|g fs IH];intros f [K [E C]] P L;inversion L;subst.
 - constructor. rewrite K;assumption.
 - apply push;[rewrite K|rewrite E|rewrite C|];try assumption.
   apply IH;[exact (link_eq _ _ _ _ P)|exact (shrink _ _ _ _ P)|assumption].
Qed.
Definition governed m m1 f := inside m m1 f /\ same_links m m1 f.
Lemma preserve m m1 f fs : governed m m1 f ->chain m f fs->
 chain m1 f fs /\ total m1 fs=total m fs.
Proof.
 intros [I H] [R [D [L [x X]]]]. pose proof (tail _ _ _ _ D I) as P.
 split;[|exact (saved _ _ _ P)]. split.
 - unfold current,ptr. rewrite (proj1 I);exact R.
 - split;[exact D|]. split;[exact (retain _ _ _ _ H P L)|exists x].
   unfold ptr. rewrite (proj1 I);exact X.
Qed.
Lemma merge m m1 m2 f : inside m m1 f->inside m1 m2 f -> inside m m2 f.
Proof.
 intros [A B] [C D]. split;[congruence|]. intros w H;rewrite (D w H);exact (B w H).
Qed.
Lemma store m f a k x : covers f (plus a k) -> inside m (write m a k x) f.
Proof.
 intros P. split;[reflexivity|]. intros w H. unfold write;cbn [mem]. unfold UPDATE.
 destruct (decide _);[subst;contradiction|reflexivity].
Qed.
Lemma write_ev m f k x : k<280 ->inside m (write m (exec f) k x) f.
Proof. intros H. apply store;left;exists k;auto. Qed.
Lemma write_cc m f k x : k<104 ->inside m (write m (cont f) k x) f.
Proof. intros H. apply store;right;exists k;auto. Qed.
Lemma cc_stable m f k j x : separate f->k<280->j<104->
 read (write m (exec f) k x) (cont f) j=read m (cont f) j.
Proof. intros H K J. apply FrameStore.diff;intro A;apply (H k j K J);symmetry;exact A. Qed.
Lemma ev_stable m f k j x : separate f->k<104->j<280->
 read (write m (cont f) k x) (exec f) j=read m (exec f) j.
Proof. intros H K J. apply FrameStore.diff;apply H;assumption. Qed.
