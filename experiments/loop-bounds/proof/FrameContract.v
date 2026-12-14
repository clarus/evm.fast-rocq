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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall.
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

Definition strict J s k t := exists n,J (image t) n /\ n<k.
Definition weak J s k t := exists n,J (image t) n /\ n<=k.
Definition delayed J s k t := exists n,J (image t) n /\ n+1<=k+active (image t).
Definition action J f (pre:World->Prop) :=
 forall s k vs,proper s->J (image s) k->pre (image s)->
 (forall t,returns s f vs t->strict J s k t) /\
 (forall err t,fails s f vs err t->delayed J s k t).
Definition recover J :=
 forall s k v t,proper s->J (image s) k->returns s handler [v] t->
 exists n,J (image t) n /\ n+active (image s)<=k.
Definition settle J :=
 forall s k t,proper s->J (image s) k->returns s epi [] t->weak J s k t.
Record laws J := {
 dispatch_ok: action J FrameCode.op FrameFields.ready;
 finish_ok: action J finish subframe;
 exception_ok: recover J;
 epilogue_ok: settle J
}.
Lemma handled J f (pre:World->Prop) s k args j t :
 action J f pre -> recover J -> proper s->J (image s) k->pre (image s)->
 run (attempt f args j) s None t ->
 strict J s k t /\ forall key w,key<>j->has key w s->has key w t.
Proof.
 intros M H P I C A. destruct (LoopCases.scope j One (lit 0) _ _ _ _ _ (lit_ok s 0) A) as (u&B&->).
 set (d0:=set_var j (V (W 0)) s) in *.
 destruct (FrameCall.caught d0 f args j u P B) as (vs&V0&Z).
 destruct (M d0 k vs P I C) as [R E].
 destruct Z as [(v&F&->)|(err&v&h&F&K&->)].
 - split;[exact (R _ F)|]. intros key w D W0. apply save;[exact D|].
   exact (other s j key _ _ D W0).
 - destruct (E _ _ F) as (n&N&T).
   pose proof (from_end _ _ _ _ _ (P:proper d0) F) as U.
   destruct (H (Meter.later d0 j err v) n err h U N K) as (l&L&Y).
   change (l+active (image v)<=n) in Y. split.
   + exists l;split;[exact L|lia].
   + intros key w D W0. apply save;[exact D|].
     apply (other (set_locals (locals d0) v) j key err w D). exact (other s j key _ _ D W0).
Qed.
