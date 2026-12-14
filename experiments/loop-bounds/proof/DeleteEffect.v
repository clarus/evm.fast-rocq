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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Stream Allowances Echo Syntax.
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases Seen Successor Population NoContinue FrameCall FrameFields FrameCode CellVars TableCode Stationary TableGuard TableWrites TableTrace TableDebit.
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
Import FrameFields WordData.
Implicit Types (e:exp 64) (i j k:N).
Import Stationary.
Implicit Types (key otherkey:varname) (ks:list varname).
Import TableGuard.
Import TableWrites.
Import TableTrace.
Import TableDebit.

Definition effect s a t := outside t=outside s \/ size t a=lower (size s a).
Definition removes ks p := forall s a v t,live p s -> record ks s a ->
 run p s (Some (panSem.Return v)) t->effect s a t.
Lemma unchanged s u t a : outside u=outside s ->effect u a t ->effect s a t.
Proof.
 intros M [A|A];[left;congruence|right]. unfold size in *. rewrite (memory_eq _ _ M) in A. exact A.
Qed.
Lemma local ks key e p :
 key<>table->(forall s a,record (key::ks) s a->record ks s a)->
 removes ks p ->removes ks (Dec key One e p).
Proof.
 intros D R M s a v t L H E. destruct (dec_run _ _ _ _ _ _ _ L E) as (x&u&_&Y&B&K&->).
 exact (M _ _ _ _ B (R _ _ (bind _ _ _ _ _ D H Y)) K).
Qed.
Lemma let_in ks ks' key f args p :
 key<>table->(forall s a,record (key::ks) s a->record ks' s a)->
 (forall s vs r t,from s f vs r t ->outside t=outside s)->
 removes ks' p->removes ks (DecCall key One f args p).
Proof.
 intros D R F M s a v t L H E.
 destruct (returning _ _ _ _ _ _ _ _ L E) as (x&u&h&(vs&_&B)&Y&X&K&->).
 pose proof (M _ _ _ _ X (R _ _ (bind _ (set_locals (locals s) u) _ _ _ D H Y)) K) as T.
 exact (unchanged s u h a (F _ _ _ _ B) T).
Qed.
Lemma exit ks e arg q : removes ks q ->removes ks (Seq (If e (panLang.Return arg) Skip) q).
Proof.
 intros M s a v t L H E. destruct (after _ _ _ _ _ L E) as [[W Y]|(u&Y&J&K)].
 - left. exact (Stationary.test (If e (panLang.Return arg) Skip) eq_refl _ _ _ Y).
 - destruct (FrameFields.fork _ _ _ _ _ _ Y) as (w&_&U). destruct (negb _).
   + destruct (Unpack.leave _ _ _ _ U) as (z&_&R&_);discriminate R.
   + destruct (LoopCases.skip _ _ _ U) as [_ ->];exact (M _ _ _ _ J H K).
Qed.
Lemma last : TableGuard.separate ->
 removes [leaf] (Dec count One previous bottom).
Proof.
 intros P s a v t L H E. destruct (dec_run _ _ _ _ _ _ _ L E) as (x&u&X&Y&B&K&->).
 pose proof (decrement _ _ _ (proj1 H) X) as T. subst x.
 right. exact (paid _ _ _ _ _ P
   (weakened _ _ _ _ (bind [leaf] s a count _ ltac:(discriminate) H Y)) (WordData.local _ _ _) B K).
Qed.
Theorem htab : TableGuard.separate->removes [] (routine guestFn_htab_del).
Proof.
 intros P. cbn [routine guestFn_htab_del body].
 do 2 (apply local;[discriminate|intros;eapply weakened;eassumption|]).
 eapply let_in with (ks':=[leaf]);[discriminate|intros;assumption|exact Stationary.find|].
 apply exit. apply local;[discriminate|intros;eapply weakened;eassumption|].
 eapply let_in with (ks':=[leaf]);[discriminate|intros;eapply weakened;eassumption|exact Stationary.compare|].
 apply exit.
 do 2 (apply local;[discriminate|intros;eapply weakened;eassumption|]).
 exact (last P).
Qed.
