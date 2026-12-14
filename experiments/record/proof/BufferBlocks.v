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
From Candidate.Round Require Import Mapped Charge Progress Affine Access PairInput Requirement BlockCode BlockRead Nibbles.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FlowCheck.
Definition block_f f := forall a b,touch (Call (Some (None,None)) f [a;b]) b.
Lemma read_second f x p :
 FLOOKUP installed f=Some ([(x,One);(blk,One)],(p,One)) ->
 requires blk mapped p -> block_f f.
Proof.
 intros F H a b s C r t E R.
 destruct (if_returns _ _ _ _ _ C E R) as (args&q&loc&ret&v&u&A&L&G&_).
 cbn [OPT_MMAP] in A.
 destruct (eval s a) as [va|],(eval s b) as [vb|] eqn:V;try discriminate A.
 injection A as K;subst args. unfold lookup_code in L. rewrite F in L.
 cbn beta iota in L. destruct (_ && _)%bool eqn:B in L;[|discriminate L].
 injection L as Q U T;subst q loc ret.
 destruct vb as [[w]| | ].
 2,3: apply Bool.andb_true_iff in B as [_ M];apply bool_decide_spec in M;
   repeat match goal with J : list.LIST_REL _ (_::_) _ |- _ => inversion J;clear J;subst end;discriminate.
 exists w;split;[exact V|].
 match type of G with evaluate (_,?st)=_ =>
   refine (H st w v u C _ G) end.
 unfold has. cbn [set_locals locals].
 change (FLOOKUP (FUPDATE (FUPDATE FEMPTY (x,va)) (blk,ValWord w)) blk = Some (ValWord w)).
 rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma k256 : block_f (strlit "keccak_absorb_block").
Proof. apply (read_second _ (strlit "stp") _ code_keccak_absorb_block keccak). Qed.
Lemma r160 : block_f (strlit "ripemd160_block").
Proof. apply (read_second _ (strlit "hp") _ code_ripemd160_block ripemd). Qed.
Lemma s256 : block_f (strlit "sha256_block").
Proof. apply (read_second _ (strlit "stp") _ code_sha256_block sha). Qed.
Lemma chunks f a x i d b e : block_f f -> callee f b -> x<>i -> 0<d<=hi ->
 bound (While e (Seq
 (Call (Some (None,None)) f [a;Op Add [Var Local x;Var Local i]])
 (Assign Local i (Op Add [Var Local i;panLang.Const (n2w d)])))) (slots d*(1+(1+b+0))).
Proof.
 intros A B D W. apply (Nibbles.progress _ _ x i d _ W).
 - apply Access.prefix,A.
 - cbn [motion combine]. destruct (decide _);[congruence|reflexivity].
 - cbn [motion combine recognize]. destruct (decide _);[|congruence].
   unfold bool_decide. destruct (decide _);[reflexivity|congruence].
 - apply Mapped.chain;[apply direct;[exact B|exact I]|apply leaf;exact I].
Qed.
