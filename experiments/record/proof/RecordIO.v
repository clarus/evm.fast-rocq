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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration Guards Affine Access WordData ScratchArena Cyclic SavedLists.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.HOL.src.combin Require Import combin.
From Candidate Require Import GasBilling FlowCheck.
Import WordData.
Implicit Types (Q:Next) (R:Result) (a w z:word 64).
Definition written s a w := set_memory ((a =+ Word w) (memory s)) s.
Lemma store s a w e f p b Q R : proper s -> gives s e a -> gives s f w ->
 (mapped a -> cert (written s a w) p b Q R) ->
 cert s (Seq (Store e f) p) b Q R.
Proof.
 intros C A B D. eapply (Contract.seq _ _ _ 0 b (fun t=>mapped a /\ t=written s a w));[|intros t [M ->];apply D,M].
 intros r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 unfold gives in A,B;rewrite A,B in E. cbn [V ValWord flatten mem_stores] in E. unfold mem_store in E.
 destruct (classical_dec _) as [M|];injection E as U V;subst;split;try (cbn [clock set_memory];lia);[|constructor].
 split;[apply (word_mapped s);assumption|reflexivity].
Qed.
Definition write3 a x y z s := written (written (written s a x) (plus a 8) y) (plus a 16) z.
Definition save3 rec f g h p :=
 Seq (Store (ref rec) (ref f))
 (Seq (Store (Op Add [ref rec;lit 8]) (ref g))
 (Seq (Store (Op Add [ref rec;lit 16]) (ref h)) p)).
Lemma store3 s a x y z rec f g h p b Q R : proper s ->
 has rec a s -> has f x s -> has g y s -> has h z s ->
 (mapped a -> cert (write3 a x y z s) p b Q R) ->
 cert s (save3 rec f g h p) b Q R.
Proof.
 intros C A X Y Z D. unfold save3. eapply (store s a x);[exact C|exact A|exact X|].
 intros M. eapply (store _ (plus a 8) y);[exact C|apply add;[exact A|reflexivity]|exact Y|].
 intros _. eapply (store _ (plus a 16) z);[exact C|apply add;[exact A|reflexivity]|exact Z|].
 intros _. exact (D M).
Qed.
Lemma inspected s e a w v : gives s e a -> memory s a=Word w ->
 eval s (panLang.Load One e)=Some v -> v=V w.
Proof.
 intros A B H. destruct (load _ _ _ H) as (b&C&_&->).
 unfold gives,V in A. rewrite A in C;injection C as C;subst b. rewrite B;reflexivity.
Qed.
Lemma load_then s e a w x q b Q R : gives s e a -> memory s a=Word w ->
 cert (set_var x (V w) s) q b Q R ->
 cert s (Seq (Assign Local x (panLang.Load One e)) q) b Q R.
Proof.
 intros A B H. apply assign_checked. intros v E;rewrite (inspected _ _ _ _ _ A B E);exact H.
Qed.
Lemma load_last s e a w x b Q R : gives s e a -> memory s a=Word w ->
 Q (set_var x (V w) s) -> cert s (Assign Local x (panLang.Load One e)) b Q R.
Proof.
 intros A B H. destruct (eval s (panLang.Load One e)) as [v|] eqn:E.
 - rewrite (inspected _ _ _ _ _ A B E) in E. eapply assign;[exact E|exact H].
 - apply invalid;intros r t L. rewrite evaluate_unfold in L;cbn [evaluate_body] in L.
   rewrite E in L;injection L as U V;subst;auto.
Qed.
Definition fetch3 top pos stop :=
 Seq (Assign Local pos (panLang.Load One (Op Add [ref top;lit 0])))
 (Seq (Assign Local stop (panLang.Load One (Op Add [ref top;lit 8])))
 (Assign Local top (panLang.Load One (Op Add [ref top;lit 16])))).
Definition place3 top pos stop x y z s :=
 set_var top (V z) (set_var stop (V y) (set_var pos (V x) s)).
Lemma restore3 s top pos stop a x y z b Q R :
 top<>pos -> top<>stop -> has top a s ->
 memory s a=Word x -> memory s (plus a 8)=Word y -> memory s (plus a 16)=Word z ->
 Q (place3 top pos stop x y z s) -> cert s (fetch3 top pos stop) b Q R.
Proof.
 intros D F A X Y Z H.
 eapply (load_then _ _ a x);[|exact X|].
 - replace a with (plus a 0) at 1 by apply zero. apply add;[exact A|reflexivity].
 - eapply (load_then _ _ (plus a 8) y);[|exact Y|].
   + apply add;[apply var;apply fresh_scope;[congruence|exact A]|reflexivity].
   + eapply (load_last _ _ (plus a 16) z);[|exact Z|exact H].
     apply add;[apply var;do 2 (apply fresh_scope;[congruence|]);exact A|reflexivity].
Qed.
