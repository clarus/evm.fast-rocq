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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue FrameStep.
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

Definition offset g n := Op Add [Var Global g;lit n] : exp 64.
Definition put g n e := Store (offset g n) e.
Definition read m a n := theWord (mem m (plus a n)).
Definition write m a n x := world (FrameFields.reg m) (((plus a n) =+ Word x) (mem m)).
Lemma same m a i x : read (write m a i x) a i=x.
Proof. unfold read,write;cbn [mem]. unfold UPDATE. destruct (decide _);[reflexivity|congruence]. Qed.
Lemma diff m a b i j x : plus b j<>plus a i -> read (write m a i x) b j=read m b j.
Proof. unfold read,write;cbn [mem]. unfold UPDATE. destruct (decide _);congruence. Qed.
Lemma elsewhere m a i j x : i<2^64->j<2^64->j<>i ->read (write m a i x) a j=read m a j.
Proof.
 intros A B H. apply diff. intro E. exact (H (Cyclic.distinct _ _ _ B A E)).
Qed.
Lemma known m f a k w : ptr m f a->cell m f k w->read m a k=w.
Proof.
 intros H (b&B&E). unfold ptr in *. rewrite H in B;injection B as B;subst b.
 unfold read. rewrite E. reflexivity.
Qed.
Lemma scalar s g k a v0 : ptr (image s) g a ->
 eval s (field g k)=Some v0 -> v0=V (read (image s) a k).
Proof.
 intros G H. destruct (Access.load _ _ _ H) as (w&E&_&T).
 assert (K:gives s (offset g k) (plus a k)) by (apply add;[exact G|reflexivity]).
 unfold gives,offset,V in K. rewrite K in E. injection E as E;subst w.
 rewrite T. unfold V,read;cbn [image mem]. destruct (memory _ _);reflexivity.
Qed.
Lemma store s t g k e a r : ptr (image s) g a->run (put g k e) s r t ->
 exists v0, eval s e=Some v0 /\
 (forall x,v0=V x -> r=None /\ image t=write (image s) a k x /\ locals t=locals s).
Proof.
 intros G [E H]. unfold put in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 assert (K:gives s (offset g k) (plus a k)) by (apply add;[exact G|reflexivity]).
 unfold gives,V in K. rewrite K in E.
 destruct (eval s e) as [v0|] eqn:V0;[|reject E].
 exists v0;split;[reflexivity|]. intros x ->.
 cbn [V ValWord flatten mem_stores] in E;unfold mem_store in E.
 destruct (classical_dec _);[|reject E]. injection E as U T. subst r t. repeat split;reflexivity.
Qed.
Lemma stored s g k e a x r t : ptr (image s) g a->gives s e x ->
 run (put g k e) s r t -> r=None /\ image t=write (image s) a k x /\ locals t=locals s.
Proof.
 intros G E A. destruct (store _ _ _ _ _ _ _ G A) as (v&Y&H).
 unfold gives in E;rewrite E in Y;injection Y as <-;exact (H _ eq_refl).
Qed.
Lemma saved s g k e a x q r t : ptr (image s) g a->gives s e x ->
 run (Seq (put g k e) q) s r t ->
 exists u,image u=write (image s) a k x /\ locals u=locals s /\ run q u r t.
Proof.
 intros G E A. destruct (LoopCases.seq _ _ _ _ _ (fun z u B=>proj1 (stored _ _ _ _ _ _ _ _ G E B)) A)
  as (u&B&C). destruct (stored _ _ _ _ _ _ _ _ G E B) as [_ [T L]];exists u;auto.
Qed.
Definition atomic s e := forall v0,eval s e=Some v0->exists x,v0=V x.
Lemma next_put s g k e a q r t : ptr (image s) g a->atomic s e->
 run (Seq (put g k e) q) s r t ->
 exists u x, gives s e x /\ image u=write (image s) a k x /\ locals u=locals s /\ run q u r t.
Proof.
 intros G S A. assert (exists x,gives s e x) as [x X].
 { destruct (separate _ _ _ _ _ A) as [[_ B]|(u&B&_)];
    destruct (store _ _ _ _ _ _ _ G B) as (v&V0&_);
    destruct (S _ V0) as [x ->];exists x;assumption. }
 destruct (saved _ _ _ _ _ _ _ _ _ G X A) as (u&Y&L&R);exists u,x;auto.
Qed.
Lemma sum s e f v0 : eval s (Op Add [e;f])=Some v0 ->
 exists x y,gives s e x /\ gives s f y /\ v0=V (word_add x y).
Proof.
 unfold gives. cbn [eval OPT_MMAP]. destruct (eval s e) as [[[x]| | ]|],(eval s f) as [[[y]| | ]|];try discriminate.
 intro E. injection E as <-. exists x,y;split;[reflexivity|split;[reflexivity|]].
 unfold V,ValWord. cbn. rewrite (proj1 WORD_ADD_0). reflexivity.
Qed.
Lemma atom_add s e f : atomic s (Op Add [e;f]).
Proof. intros v H. destruct (sum _ _ _ _ H) as (x&y&_&_&->). eexists;reflexivity. Qed.
Lemma atom_load s e : atomic s (panLang.Load One e).
Proof. intros v H. destruct (Access.load _ _ _ H) as (x&_&_&->). destruct (memory _ _);eexists;reflexivity. Qed.
