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
From Candidate.Round Require Import Mapped Charge Progress WordData Contract Invoke Carried AtZero JumpStep MergeMove Meter Scoped Walks.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition leftName := strlit "left".
Definition rightName := strlit "right".
Definition mid := strlit "mid".
Definition width := strlit "width".
Definition j := strlit "j".
Definition k := strlit "k".
Definition below x y := Cmp Less (ref x) (ref y).
Definition pairTest := Op And [truth (below ix mid);truth (below j rightName)].
Lemma active s : enabled pairTest s ->
 exists a b c d,has ix a s /\ has mid b s /\ has j c s /\ has rightName d s /\
 ReachGuard.index true a<ReachGuard.index true b /\ ReachGuard.index true c<ReachGuard.index true d.
Proof.
 intros (w&A&B&T). pose proof A as A0. cbn [pairTest truth below eval OPT_MMAP ref lit ValWord] in A.
 destruct (FLOOKUP (locals s) ix) as [[[a]| | ]|] eqn:X;try discriminate A.
 destruct (FLOOKUP (locals s) mid) as [[[b]| | ]|] eqn:Y;try discriminate A.
 destruct (FLOOKUP (locals s) j) as [[[c]| | ]|] eqn:Z;try (destruct (word_cmp _ _ _) in A;discriminate A).
 destruct (FLOOKUP (locals s) rightName) as [[[d]| | ]|] eqn:U;try (destruct (word_cmp _ _ _) in A;discriminate A).
 pose proof (test_pair _ _ _ _ _ (WordData.compare s Less (ref ix) (ref mid) a b X Y)
    (WordData.compare s Less (ref j) (ref rightName) c d Z U)) as G.
 unfold pairTest,below in A0. unfold Contract.test in G. rewrite G in A0.
 destruct (word_cmp Less a b && word_cmp Less c d)%bool eqn:J;[|injection A0 as R;subst;discriminate B].
 apply Bool.andb_true_iff in J as [J K].
 exists a,b,c,d;split;[exact X|]. split;[exact Y|]. split;[exact Z|]. split;[exact U|].
 exact (conj (lt_index true _ _ J) (lt_index true _ _ K)).
Qed.
Definition space s := 2*last-(value true ix s+value true j s).
Lemma progress p : advances ix j p -> motion unitUp mid p=Some false ->
 rank pairTest p space (2*last).
Proof.
 intros A M;split;[intros;unfold space;lia|]. intros s C G.
 destruct (active _ G) as (a&b&c&d&X&Y&Z&T&P&Q).
 pose proof (ReachGuard.span true b) as B. pose proof (ReachGuard.span true d) as D.
 unfold space. rewrite (value_has true _ _ _ X),(value_has true _ _ _ Z).
 split;[lia|]. intros r t E R.
 destruct (MotionProof.sound _ _ _ _ M b (dec_clock s) r t Y E
     ltac:(destruct r as [[]|];try contradiction;exact I)) as [-> _].
 destruct (A (dec_clock s) t E a c X Z) as [[U V]|[U V]];
  rewrite (value_has true _ _ _ U),(value_has true _ _ _ V),ReachGuard.advance by lia;lia.
Qed.
Lemma priced p b : advances ix j p -> motion unitUp mid p=Some false ->
 Meter.finite p b -> Meter.finite (While pairTest p) (2*last*(1+b)).
Proof. intros A M;exact (Walks.repeated _ _ _ _ _ (progress p A M)). Qed.
