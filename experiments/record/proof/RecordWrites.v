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
From Candidate.Round Require Import Mapped Progress Affine Access PairInput Requirement Halve Bindings Merkle TreeReturn.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FlowCheck Propagate InputGuard.
Definition outputCall f :=
 forall x y, touch (Call (Some (None,None)) f [x;y]) y.
Lemma two_args f x p : x<>output ->
 FLOOKUP installed f=Some ([(x,One);(output,One)],(p,One)) ->
 requires output mapped p -> outputCall f.
Proof.
 intros D F H a b s C r t E R.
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
 change (FLOOKUP (FUPDATE (FUPDATE FEMPTY (x,va)) (output,ValWord w)) output = Some (ValWord w)).
 rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma after_tree x y z q : requires output mapped
   (Seq (Call (Some (None,None)) treeName [x;y;z;ref output]) q).
Proof. apply Requirement.first;[apply no_call|apply permit,out_hit]. Qed.
Ltac no_early :=
 repeat first [apply InputGuard.chain|apply Propagate.no_loop|apply Propagate.no_if|
 apply Propagate.no_dec|apply Propagate.no_call|apply Propagate.no_store|
 apply Propagate.no_byte|apply Propagate.no_assign|apply Propagate.no_skip].
Ltac to_root :=
 first [apply after_tree|
  apply Requirement.keep_call;[discriminate|to_root]|
  apply Requirement.keep_var;[discriminate|to_root]|
  apply Requirement.before;[solve [no_early]|reflexivity|to_root]].
Theorem writes_htr_withdrawal : outputCall (strlit "htr_withdrawal").
Proof.
 apply (two_args _ (strlit "w") (routine guestFn_htr_withdrawal));[discriminate|exact code_htr_withdrawal|].
 cbn [routine guestFn_htr_withdrawal body]. to_root.
Qed.
Theorem writes_htr_deposit : outputCall (strlit "htr_deposit").
Proof.
 apply (two_args _ (strlit "e") (routine guestFn_htr_deposit));[discriminate|exact code_htr_deposit|].
 cbn [routine guestFn_htr_deposit body]. to_root.
Qed.
Theorem writes_htr_wdreq : outputCall (strlit "htr_wdreq").
Proof.
 apply (two_args _ (strlit "e") (routine guestFn_htr_wdreq));[discriminate|exact code_htr_wdreq|].
 cbn [routine guestFn_htr_wdreq body]. to_root.
Qed.
Theorem writes_htr_cons : outputCall (strlit "htr_cons").
Proof.
 apply (two_args _ (strlit "e") (routine guestFn_htr_cons));[discriminate|exact code_htr_cons|].
 cbn [routine guestFn_htr_cons body]. to_root.
Qed.
Theorem writes_htr_bdep : outputCall (strlit "htr_bdep").
Proof.
 apply (two_args _ (strlit "e") (routine guestFn_htr_bdep));[discriminate|exact code_htr_bdep|].
 cbn [routine guestFn_htr_bdep body]. to_root.
Qed.
Theorem writes_htr_bexit : outputCall (strlit "htr_bexit").
Proof.
 apply (two_args _ (strlit "e") (routine guestFn_htr_bexit));[discriminate|exact code_htr_bexit|].
 cbn [routine guestFn_htr_bexit body]. to_root.
Qed.
