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
Lemma code_htab_first_diff : FLOOKUP installed (strlit "htab_first_diff")=binding guestFn_htab_first_diff.
Proof. exact (eq_refl (binding guestFn_htab_first_diff) <: FLOOKUP installed (strlit "htab_first_diff")=binding guestFn_htab_first_diff). Qed.
Lemma code_nodedb_build : FLOOKUP installed (strlit "nodedb_build")=binding guestFn_nodedb_build.
Proof. exact (eq_refl (binding guestFn_nodedb_build) <: FLOOKUP installed (strlit "nodedb_build")=binding guestFn_nodedb_build). Qed.
