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
From Candidate.Round Require Import Mapped Charge Progress Sweep Meter Quiet Rate.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Stdlib Require Import List.
Import ListNotations.
Lemma one test : admissible test -> forall m f, free m -> free (improve test m f).
Proof.
 intros S m f A. unfold improve.
 destruct (FLOOKUP installed f) as [[ps [p sh]]|] eqn:E;[|assumption].
 destruct (test m p) as [b|] eqn:B;[|assumption].
 destruct (match m f with Some x => x<=?b | None => false end);[assumption|].
 apply Meter.insert;[exact A|]. intros args q loc ret L. unfold lookup_code in L. rewrite E in L.
 destruct (_ && _)%bool in L;[|discriminate L]. injection L as Q U K;subst. exact (S _ A _ _ B).
Qed.
Lemma many test : admissible test -> forall fs m, free m -> free (sweep test fs m).
Proof. intros T. induction fs;intros;[assumption|apply IHfs,one;assumption]. Qed.
Lemma lookup_ok fs m : free m -> free (lookup (snapshot fs m)).
Proof.
 intro A. induction fs as [|x fs IH].
 - apply existing,Charge.empty.
 - intros f b. change ((if decide (x=f) then m x else lookup (snapshot fs m) f)=Some b -> child blank f b).
   destruct (decide _);[subst;apply A|apply IH].
Qed.
Lemma record_menu test fs xs m ds :
 admissible test -> free m -> snapshot xs (sweep test fs m)=ds -> free (lookup ds).
Proof. intros T M <-. apply lookup_ok,many;assumption. Qed.
