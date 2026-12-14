From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.pancake.semantics Require crepSem.
From InitE.Compilation Require Import FrontendCrep FrontendGlobals.
From InitE.InitE Require Import Parameters SourceSemantics.
From InitE.Guest Require Import HostMemory GasLimit.
From Candidate Require Import Ending Globalize ToCrep Prepared DirectCrep Tight.
Open Scope N_scope.
From Candidate Require Import WordReady.
From Galette.cakeml.pancake.semantics Require panSem.
Definition image i (mem : word 64 -> panSem.word_lab 64) : crepSem.state 64 HostMemory :=
 crepSem.mk_state FEMPTY FEMPTY (alist_to_fmap crep) mem
   (ordinaryDomain UNION free) sharedDomain 0 false (sourceFfi i) (n2w sourceBase) (n2w stackStart).
Theorem flex_start i s k o e mem :
 (forall a, ordinaryDomain a -> sourceMemory a = mem a) -> sourceBehaviour i = Terminate o e ->
 ready i s -> Minimal s entryName k o e ->
 crepDone (image i mem) entryName (SUC k) o e.
Proof.
 intros Same T R M. apply (decls_clock (expanded_m i mem) (image i mem) globals).
 split;[repeat split;reflexivity|]. split;[exact renamed_unique|]. split;[reflexivity|].
 split;[rewrite direct;reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact renamed_local|]. split;[exact renamed_functions|]. split;[exact exc_fit|].
 exact (flex_global i s k o e mem Same T R M).
Qed.
