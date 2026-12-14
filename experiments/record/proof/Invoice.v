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
From Candidate.Round Require Import Mapped Charge Buffers Estimate Meter MeterCall.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D:Policy) (m:Table).
Definition auto (f:funname) (m:Table) b :=
 match m f with Some n=>if n<=?b then Some n else None | _=>None end.
Definition opened m b f := match auto f m b with Some _=>false | None=>true end.
Definition bill m b : Table :=
 fun f=>match auto f m b with Some n=>Some n | None=>Some 0 end.
Definition objective m b f : Sample := if opened m b f then dropped else none.
Definition select m b r := policy (objective m b) r.
Lemma eligible m b r : menu m -> valid (select m b r) (bill m b).
Proof.
 intros M f n H. unfold bill,auto in H. destruct (m f) as [z|] eqn:G.
 - destruct (z<=?b) eqn:B.
   + injection H as H;subst. apply include;exact (M _ _ G).
   + injection H as H;subst. intros args p loc ret L s u t C E R.
     cbn [select calls]. unfold objective,opened,auto. rewrite G,B. unfold dropped;rewrite E;cbn [snd];lia.
 - injection H as H;subst. intros args p loc ret L s u t C E R.
   cbn [select calls]. unfold objective,opened,auto. rewrite G. unfold dropped;rewrite E;cbn [snd];lia.
Qed.
Definition loopOK D (loop:exp 64 -> prog 64 -> option N) :=
 forall e p b,loop e p=Some b -> cost D (While e p) b.
Definition allLoops (_:exp 64) (_:prog 64):=Some 0.
Definition noLoops (_:exp 64) (_:prog 64):=@None N.
Lemma all_ok D : repeats D=dropped -> loopOK D allLoops.
Proof. intros H e p b K;injection K as K;subst;apply charge_loop;assumption. Qed.
Lemma no_ok D : loopOK D noLoops.
Proof. intros e p b K;discriminate K. Qed.
Fixpoint price (loop:exp 64 -> prog 64 -> option N) m p : option N :=
 match p with
 | Seq l r=>joinCost N.add (price loop m l) (price loop m r)
 | If _ l r=>joinCost N.max (price loop m l) (price loop m r)
 | Dec _ _ _ a=>price loop m a
 | DecCall _ _ f _ a =>joinCost N.add (enter (m f)) (price loop m a)
 | Call (Some (_,Some (_,(_,q)))) f _=>joinCost N.add (enter (m f)) (estimate emptyTable q)
 | Call _ f _=>enter (m f)
 | While e q=>loop e q
 | Tick=>Some 1
 | _=>Some 0 end.
Theorem priced D m loop : valid D m -> loopOK D loop ->
 forall p b,price loop m p=Some b -> cost D p b.
Proof.
 intros M L. fix IH 1. intros p b E.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f xs|x sh f xs q| | | | | | |];cbn [price] in E.
 all: try solve [injection E as E;subst;apply promote,leaf;exact I].
 - apply Meter.dec;apply IH,E.
 - destruct (price loop m p) as [a|] eqn:A,(price loop m q) as [c|] eqn:B;
   inversion E; subst. apply Meter.seq;apply IH;assumption.
 - destruct (price loop m p) as [a|] eqn:A,(price loop m q) as [c|] eqn:B;
   inversion E; subst. apply Meter.branch;apply IH;assumption.
 - apply L,E.
 - destruct k as [[dest [[id [y q]]|]]|];destruct (m f) as [a|] eqn:G;try discriminate E.
   + destruct dest as [[vk z]|];destruct (estimate emptyTable q) as [c|] eqn:K;try discriminate E;
     injection E as E;subst; eapply MeterCall.caught;[exact (M _ _ G)|apply (estimate_sound _ Charge.empty),K|exact (M _ _ G)|apply (estimate_sound _ Charge.empty),K].
   + destruct dest as [[vk z]|];injection E as E;subst;eapply MeterCall.direct;[exact (M _ _ G)|exact I|exact (M _ _ G)|exact I].
   + injection E as E;subst;eapply MeterCall.direct;[exact (M _ _ G)|exact I].
 - destruct (m f) as [a|] eqn:G;[|discriminate E].
   destruct (price loop m q) as [c|] eqn:A;[|discriminate E].
   injection E as E;subst. eapply MeterCall.after;[exact (M _ _ G)|apply IH,A].
 - injection E as E;subst. exact (promote _ _ _ tick).
Qed.
Definition extends D f r :=
 policy (fun g=>if decide (f=g) then inspect D else none) r.
Lemma propagate D f r fn b : FLOOKUP installed f=binding fn ->
 cost D (routine fn) b -> child (extends D f r) f b.
Proof.
 intros F A. eapply Meter.assign;[exact F|].
 cbn [extends calls]. destruct (decide _);[exact A|congruence].
Qed.
