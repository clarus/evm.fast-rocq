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
From Candidate.VisitBounds Require Import Completion Unpack LoopCases Seen Successor Population FrameCode FrameFields FrameCall FrameContract NoContinue Grade.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
Import asm panLang WordData.
Implicit Types (x y c d:word 64).
Implicit Types (m:World) (J:World->N->Prop).
Import FrameCode FrameFields FrameCall FrameContract.
Implicit Types (b k n:N).
Import Grade.
Implicit Types (l:Level).

Lemma dead J target p final : ensures J target p Closed final.
Proof. intros s k r t P (n&I&H);contradiction. Qed.
Lemma dec J tgt j sh e p l res :
 ensures J tgt p l res->ensures J tgt (Dec j sh e p) l res.
Proof.
 intros M s k r t P I A. destruct (Unpack.scope _ _ _ _ _ _ _ A) as (v&u&_&_&H&->).
 exact (M (set_var j v s) _ _ _ P I H).
Qed.
Lemma choose J tgt e p q l a l1 res :
 ensures J tgt p l a->ensures J tgt q l l1->both a l1=Some res->
 ensures J tgt (If e p q) l res.
Proof.
 intros M N G s k r t P I A. destruct (FrameFields.fork _ _ _ _ _ _ A) as (w&_&H).
 eapply after_join;[exact G|]. destruct (negb _);[left;eapply M|right;eapply N];eassumption.
Qed.
Lemma seq J tgt p q l mid res :
 ensures J tgt p l mid->ensures J tgt q mid res->ensures J tgt (Seq p q) l res.
Proof.
 intros M N s k r t P I A.
 destruct (Unpack.separate _ _ _ _ _ A) as [[B H]|(u&H&K)].
 - specialize (M _ _ _ _ P I H). destruct r;[exact M|contradiction].
 - exact (N _ _ _ _ (outcome_ok _ _ _ _ P H) (M _ _ _ _ P I H) K).
Qed.
Lemma skip J tgt l : ensures J tgt Skip l l.
Proof.
 intros s k r t P I A. destruct (LoopCases.skip _ _ _ A) as [-> ->]. exact I.
Qed.
Lemma assign J tgt j e l : ensures J tgt (Assign Local j e) l l.
Proof.
 intros s k r t P I A. destruct (Unpack.setting _ _ _ _ _ A) as (v&_&->&->). exact I.
Qed.
Lemma raised s id e r t : run (Raise id e) s r t->exists v,r=Some (Exception id v) /\ t=empty_locals s.
Proof.
 intros [E H]. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (FLOOKUP _ _);[|reject E]. destruct (eval s e) as [v|];[|reject E].
 destruct (_ && _)%bool;[|reject E]. injection E as U V0. subst. exists v;auto.
Qed.
Lemma throw J tgt j e l : ensures J tgt (Raise j e) l Closed.
Proof.
 intros s k r t P I A. destruct (raised _ _ _ _ _ A) as (v&->&->).
 intros _. exact (delayed_open _ _ _ _ I).
Qed.
Lemma exit J tgt e l : can_weaken l tgt=true->ensures J tgt (panLang.Return e) l Closed.
Proof.
 intros W0 s k r t P I A. destruct (Unpack.leave _ _ _ _ A) as (v&_&->&->).
 exact (imply _ _ _ _ _ W0 I).
Qed.
Lemma transfer J tgt p : ensures J tgt p Open Closed ->
 forall s n r t,proper s->J (image s) n->ready (image s)->run p s r t->post J tgt Closed n r (image t).
Proof.
 intros M s n r t P I R H. refine (M s n r t P _ H).
 exists n;split;[exact I|split;[reflexivity|exact R]].
Qed.
Lemma sound J tgt name fn : FLOOKUP installed name=binding fn ->
 ensures J tgt (routine fn) Open Closed ->specification J name tgt.
Proof.
 intros F M vs s n r t P I R (p&loc&ret&A&H&_).
 unfold lookup_code in A;rewrite F in A. destruct fn;try discriminate A.
 unfold binding in A. destruct (_ && _)%bool in A;[|discriminate A].
 injection A as U V0 T. subst p. exact (transfer _ _ _ M (Meter.entry s loc) n r t P I R H).
Qed.
