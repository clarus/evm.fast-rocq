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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Buffers PairInput CopySpan CopyReturn HeapCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FlowCheck Propagate InputGuard.
Theorem zero_result n s v t : proper s -> has lim (n2w n) s -> 32<=n<2^64 ->
 evaluate (routine guestFn_memzero,s)=(Some (panSem.Return v),t) ->
 reads s (Var Local dst) /\ n<2^35.
Proof.
 revert n s v t. cbn [routine guestFn_memzero body]. apply head_run.
 apply branch;[apply regroup;apply (through 32)|apply (through 8)].
 all: try reflexivity;try solve [left;reflexivity|right;reflexivity].
 all: try solve [repeat first [apply InputGuard.chain|apply Propagate.no_store|apply Propagate.no_byte|apply Propagate.no_assign]].
 all: try solve [repeat first [apply store_end|apply store_seq;[apply word_store || apply byte_store|]]].
 all: apply Access.prefix;first [apply word_write,scalar_const|apply byte_write].
Qed.
Lemma zero_effect s x z n r t : proper s -> eval s z=Some (ValWord (n2w n)) ->
 32<=n<2^64 -> evaluate (Call (Some (None,None)) zeroName [x;z],s)=(r,t) ->
 stays r -> reads s x /\ n<2^35.
Proof.
 intros C Z H E R. destruct (if_returns _ _ _ _ _ C E R) as (args&q&loc&ret&v&u&A&L&G&_).
 cbn [OPT_MMAP] in A. rewrite Z in A.
 destruct (eval s x) as [a|] eqn:B;try discriminate A.
 injection A as D;subst args.
 unfold lookup_code,zeroName in L. rewrite code_memzero in L.
 change (binding guestFn_memzero) with
 (Some ([(dst,One);(lim,One)],(routine guestFn_memzero,One))) in L.
 cbn beta iota in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as Q U T;subst q loc ret.
 match type of G with evaluate (_,?st)=_ =>
   destruct (zero_result n st v u C ltac:(reflexivity) H G) as [(w&W&M) K] end.
 change (Some a=Some (ValWord w)) in W. injection W as W;subst a.
 split;[exists w;auto|exact K].
Qed.
Lemma zero400 x : touch (Call (Some (None,None)) zeroName [x;panLang.Const (n2w 400)]) x.
Proof.
 intros s C r t E R. exact (proj1 (zero_effect s x (panLang.Const (n2w 400)) 400 _ _ C eq_refl ltac:(lia) E R)).
Qed.
