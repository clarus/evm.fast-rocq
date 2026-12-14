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
From Candidate Require Import FunSize Numbered.
From Stdlib Require Import List.

(** Number of steps at one degree. The edge relation records the
    next leading coefficient, or None when the degree goes down.
    It need not be total on arbitrary inputs. *)
Definition Graph := N -> option N -> Prop.
Definition single (edge:Graph) :=
 forall x a b,edge x a -> edge x b -> a=b.
Section Streak.
Variable size:N.
Variable edge:Graph.
Hypothesis one:single edge.
Inductive span : N -> N -> Prop :=
| last x : x<size -> edge x None -> span x 1
| more x y n : x<size -> edge x (Some y) -> span y n -> span x (N.succ n).
Lemma unique x n : span x n -> forall m,span x m -> n=m.
Proof.
 intros P;induction P as [x X A|x y n X A B IH];intros m V;inversion V;subst;
 try reflexivity;
 match goal with
 | F: edge x None, G:edge x (Some _) |- _ => discriminate (one _ _ _ F G)
 | G: edge x (Some ?z) |- _ => assert (K:y=z) by (pose proof (one _ _ _ A G);congruence);
    subst z;f_equal;apply IH;assumption
 end.
Qed.
Lemma prior x n : span x (N.succ n) -> 0<n -> exists y, span y n.
Proof. intros H G;inversion H;subst;[lia|]. eexists; eapply eq_ind;[eassumption|lia]. Qed.
Lemma bounded x n : span x n -> n<=size.
Proof.
 intros X. set (l:=List.map N.of_nat (seq 0 (N.to_nat size))).
 assert (K:forall a m,span a m->In a l).
 { intros a m H. assert (A:a<size) by (inversion H;assumption).
   apply in_map_iff. exists (N.to_nat a);split;[apply N2Nat.id|apply in_seq;lia]. }
 pose proof (length_price span (fun a b c H=>unique a b H c) prior l x n K X) as L.
 unfold count,l in L;rewrite length_map,length_seq,N2Nat.id in L;exact L.
Qed.
End Streak.

Section Descent.
Context (size gate:N) (rel:N -> Graph).
Hypothesis deterministic:forall d,single (rel d).
(** Build the count back from the final disabled guard. *)
Definition bill d x n := if d <? gate then n=0 else
 exists z,span size (rel d) x z /\ n<=(d-gate)*size+z.
Lemma start d x : d<gate -> bill d x 0.
Proof. unfold bill;intros H;apply N.ltb_lt in H. rewrite H;auto. Qed.
Lemma limit d x n : bill d x n -> n<=(1+d-gate)*size.
Proof.
 unfold bill. destruct (d<?gate) eqn:E;[intros ->;apply N.le_0_l|].
 apply N.ltb_ge in E. intros [z [H V]].
 pose proof (bounded _ _ (deterministic d) x z H).
 replace (1+d-gate) with (1+(d-gate)) by lia;rewrite N.mul_add_distr_r;lia.
Qed.
Lemma step d x k y n :
 gate<=d -> x<size -> bill k y n ->
 (k<d /\ rel d x None) \/ (k=d /\ rel d x (Some y)) ->
 bill d x (1+n).
Proof.
 intros A B M T. unfold bill. rewrite (proj2 (N.ltb_ge _ _) A).
 destruct T as [[L U]|[L U]].
 - exists 1;split;[constructor;assumption|].
   pose proof (limit _ _ _ M). assert ((1+k-gate)*size<=(d-gate)*size) by (apply N.mul_le_mono_r;lia). lia.
 - subst k. unfold bill in M;rewrite (proj2 (N.ltb_ge _ _) A) in M.
   destruct M as [z [P Q]]. exists (N.succ z);split;[eapply more;eassumption|lia].
Qed.
End Descent.
