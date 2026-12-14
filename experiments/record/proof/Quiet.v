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
From Candidate.Round Require Import Mapped Charge Meter MeterCall Invoice.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Theorem silent p s : inspect blank p s=0.
Proof.
 revert p s;fix IH 1. intros p s.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f xs|x sh f xs q| | | | | | |];cbn [inspect];try reflexivity.
 - destruct (eval s e) as [v|];[|reflexivity]. destruct (bool_decide _);[apply IH|reflexivity].
 - rewrite IH;destruct (evaluate (p,s)) as [[z|] u];[reflexivity|apply IH].
 - destruct (eval s e) as [[[z]| | ]|];try reflexivity. destruct (negb _);apply IH.
 - unfold probe;destruct (OPT_MMAP _ _) as [args|];[|reflexivity].
   destruct (lookup_code _ _ _) as [[a [loc ret]]|];[|reflexivity].
   destruct (clock s=?0);reflexivity.
 - destruct (OPT_MMAP _ _) as [args|];[|reflexivity].
   destruct (lookup_code _ _ _) as [[a [loc ret]]|];[|reflexivity].
   destruct (clock s=?0);[reflexivity|].
   destruct (evaluate (a,_)) as [[[| | | |v| | ]|] u];try reflexivity.
   destruct (_ && _)%bool;[apply IH|reflexivity].
Qed.
Theorem exact_cost p b : cost blank p b <-> Meter.finite p b.
Proof.
 split;intros A s r t P E R;specialize (A _ _ _ P E R);rewrite ?silent in *;exact A.
Qed.
Definition free (m:Table) := valid blank m.
Lemma release m b r : free m -> valid (Invoice.select m b r) (bill m b).
Proof.
 intros M f n H. unfold bill,auto in H. destruct (m f) as [z|] eqn:G.
 - destruct (z<=?b) eqn:B.
   + injection H as H;subst. intros args p loc ret L. cbn [Invoice.select calls].
     unfold objective,opened,auto. rewrite G,B. exact (M _ _ G _ _ _ _ L).
   + injection H as H;subst. intros args p loc ret L s u t C E R.
     cbn [Invoice.select calls]. unfold objective,opened,auto. rewrite G,B. unfold dropped;rewrite E;cbn [snd];lia.
 - injection H as H;subst. intros args p loc ret L s u t C E R.
   cbn [Invoice.select calls]. unfold objective,opened,auto. rewrite G. unfold dropped;rewrite E;cbn [snd];lia.
Qed.
Lemma after f b x sh xs q c : child blank f b -> Meter.finite q c ->
 Meter.finite (DecCall x sh f xs q) (1+b+c).
Proof.
 intros A B. apply exact_cost. eapply MeterCall.after;[exact A|apply exact_cost;exact B].
Qed.
Lemma seq p q a b : Meter.finite p a -> Meter.finite q b -> Meter.finite (Seq p q) (a+b).
Proof. intros A B;apply exact_cost,Meter.seq;apply exact_cost;assumption. Qed.
Lemma dec x sh e p b : Meter.finite p b -> Meter.finite (Dec x sh e p) b.
Proof. intros A;apply exact_cost,Meter.dec,exact_cost;assumption. Qed.
Lemma branch e p q a b : Meter.finite p a -> Meter.finite q b ->
 Meter.finite (If e p q) (N.max a b).
Proof. intros A B;apply exact_cost,Meter.branch;apply exact_cost;assumption. Qed.
