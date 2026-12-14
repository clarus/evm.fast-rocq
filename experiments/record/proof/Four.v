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
From Candidate.Round Require Import Mapped Charge Progress Meter Stream Attach Wrapped MeasuredPhase.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
Implicit Types (D E F G H:Policy) (A B C U T:Sample).
Definition mix (a b c d:N) := 1367253*a+233505*b+26130*c+654*d.
Definition less D E F G H := (forall f p s, calls D f p s <= mix (calls E f p s) (calls F f p s) (calls G f p s) (calls H f p s)) /\
  (forall p s,repeats D p s<=mix (repeats E p s) (repeats F p s) (repeats G p s) (repeats H p s)).
Lemma quiet : less blank blank blank blank blank.
Proof. split;intros;apply N.le_0_l. Qed.
Lemma pair (a x y z u b w j k v:N) :
 a<=mix x y z u -> b<=mix w j k v -> a+b<=mix (x+w) (y+j) (z+k) (u+v).
Proof. unfold mix;lia. Qed.
Lemma probe_le D E F G H f xs s : less D E F G H -> probe D f xs s<=mix (probe E f xs s) (probe F f xs s) (probe G f xs s) (probe H f xs s).
Proof.
 intros M. unfold probe. destruct (OPT_MMAP _ _);[|apply N.le_0_l].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|];[|apply N.le_0_l].
 destruct (clock s=?0);[apply N.le_0_l|apply (proj1 M)].
Qed.
Lemma tally_le A B C U T : (forall p s,A p s<=mix (B p s) (C p s) (U p s) (T p s)) ->
 forall n e p s,tally n e p A s<=mix (tally n e p B s) (tally n e p C s) (tally n e p U s) (tally n e p T s).
Proof.
 intros V. induction n as [|n IH];intros e p s;[apply N.le_0_l|]. cbn [tally].
 destruct (eval s e) as [[[w]| | ]|];try apply N.le_0_l.
 destruct (negb _);[|apply N.le_0_l]. destruct (clock s=?0);[apply N.le_0_l|].
 destruct (evaluate (p,_)) as [z u]. apply pair;[apply V|].
 destruct (onward z);[apply IH|apply N.le_0_l].
Qed.
Lemma total_le A B C U T e p s : (forall p s,A p s<=mix (B p s) (C p s) (U p s) (T p s)) ->
 total A (While e p) s<=mix (total B (While e p) s) (total C (While e p) s) (total U (While e p) s) (total T (While e p) s).
Proof. intros H. unfold total. apply tally_le,H. Qed.
Theorem inspect_le D E F G H : less D E F G H -> forall p s,inspect D p s<=mix (inspect E p s) (inspect F p s) (inspect G p s) (inspect H p s).
Proof.
 intros M. fix IH 1. intros p s.
 destruct p as [|x sh e q| | | | | |p q|e p q|e q| | |k f xs|x sh f xs q| | | | | | |];
 cbn [inspect];try apply N.le_0_l.
 - destruct (eval s e);[|apply N.le_0_l]. destruct (bool_decide _);[apply IH|apply N.le_0_l].
 - apply pair;[apply IH|]. destruct (evaluate (p,s)) as [[r|] t];[apply N.le_0_l|apply IH].
 - destruct (eval s e) as [[[w]| | ]|];try apply N.le_0_l. destruct (negb _);apply IH.
 - apply (proj2 M).
 - apply probe_le;exact M.
 - destruct (OPT_MMAP _ _);[|apply N.le_0_l].
   destruct (lookup_code _ _ _) as [[a [loc ret]]|];[|apply N.le_0_l].
   destruct (clock s=?0);[apply N.le_0_l|]. apply pair;[apply (proj1 M)|].
   destruct (evaluate (a,_)) as [[[| | | |v| | ]|] u];try apply N.le_0_l.
   destruct (_ && _)%bool;[apply IH|apply N.le_0_l].
Qed.
Lemma up D E F G H f : less D E F G H -> less (above D f) (above E f) (above F f) (above G f) (above H f).
Proof.
 intros M. split;intros;cbn [above calls repeats];[destruct (decide _);[apply inspect_le,M|]|];apply N.le_0_l.
Qed.
Lemma chain D E F G H s k : less D E F G H -> debt D s k <= mix (debt E s k) (debt F s k) (debt G s k) (debt H s k).
Proof.
 intros M. unfold debt. apply inspect_le.
 unfold schedule, stage8,stage7,stage6,stage5,stage4,stage3,stage2,stage1,stage0.
 repeat apply up;exact M.
Qed.
