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
Implicit Types (D E:Policy) (A B:Sample).
Definition less K D E := (forall f p s, calls D f p s <= K*calls E f p s) /\
  (forall p s,repeats D p s<=K*repeats E p s).
Lemma quiet K : less K blank blank.
Proof. split;intros;apply N.le_0_l. Qed.
Lemma pair a x b y K : a<=K*x -> b<=K*y -> a+b<=K*(x+y).
Proof. rewrite N.mul_add_distr_l;intros;apply N.add_le_mono;assumption. Qed.
Lemma probe_le K D E f xs s : less K D E -> probe D f xs s<=K*probe E f xs s.
Proof.
 intros M. unfold probe. destruct (OPT_MMAP _ _);[|apply N.le_0_l].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|];[|apply N.le_0_l].
 destruct (clock s=?0);[apply N.le_0_l|apply (proj1 M)].
Qed.
Lemma tally_le K A B : (forall p s,A p s<=K*B p s) ->
 forall n e p s,tally n e p A s<=K*tally n e p B s.
Proof.
 intros H. induction n as [|n IH];intros e p s;[apply N.le_0_l|]. cbn [tally].
 destruct (eval s e) as [[[w]| | ]|];try apply N.le_0_l.
 destruct (negb _);[|apply N.le_0_l]. destruct (clock s=?0);[apply N.le_0_l|].
 destruct (evaluate (p,_)) as [z u]. apply pair;[apply H|].
 destruct (onward z);[apply IH|apply N.le_0_l].
Qed.
Lemma total_le K A B e p s : (forall p s,A p s<=K*B p s) ->
 total A (While e p) s<=K*total B (While e p) s.
Proof. intros H. unfold total. apply tally_le,H. Qed.
Theorem inspect_le K D E : less K D E -> forall p s,inspect D p s<=K*inspect E p s.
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
Lemma up K D E f : less K D E -> less K (above D f) (above E f).
Proof.
 intros M. split;intros;cbn [above calls repeats];[destruct (decide _);[apply inspect_le,M|]|];apply N.le_0_l.
Qed.
Lemma chain K D E s k : less K D E -> debt D s k <= K*debt E s k.
Proof.
 intros M. unfold debt. apply inspect_le.
 unfold schedule, stage8,stage7,stage6,stage5,stage4,stage3,stage2,stage1,stage0.
 repeat apply up;exact M.
Qed.
