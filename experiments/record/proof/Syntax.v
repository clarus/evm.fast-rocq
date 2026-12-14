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
From Candidate.Round Require Import Mapped.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Stdlib Require Import List.
Import panLang.
Local Open Scope N_scope.
Definition names (x y:mlstring) : {x=y}+{x<>y} := decide (x=y).
Definition words (x y:word 64) : {x=y}+{x<>y} := decide (x=y).
Fixpoint shapes (x y:shape) {struct x} : {x=y}+{x<>y}.
Proof. decide equality;[apply list_eq_dec;apply shapes|apply names]. Defined.
Fixpoint expressions (x y:exp 64) {struct x} : {x=y}+{x<>y}.
Proof.
 decide equality;try apply names;try apply words;try apply N.eq_dec;try apply shapes;
 try (apply list_eq_dec;apply expressions);try (apply list_eq_dec;decide equality;first [apply expressions|apply names]);
 try decide equality.
Defined.
Fixpoint programs (x y:prog 64) {struct x} : {x=y}+{x<>y}.
Proof.
 decide equality;try apply names;try apply expressions;try apply shapes;
 try (apply list_eq_dec;apply expressions);
 repeat first [apply names|apply programs|decide equality].
Defined.
Eval vm_compute in (if programs (While (Const (n2w 0)) Skip) (While (Const (n2w 0)) Skip) then true else false).
