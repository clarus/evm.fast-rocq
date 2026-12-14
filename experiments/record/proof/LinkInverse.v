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
From Candidate.Round Require Import Mapped WordData Access Octets FiniteWalk Link.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (m:bool) (w z b:word 64).
Lemma assigned s d r t :
 evaluate (Assign Local n (get d),s)=(r,t) -> stays r -> exists z,gives s (get d) z.
Proof.
 intros E R;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s (get d)) as [v|] eqn:G;[|injection E as U _;subst;contradiction].
 destruct (scalar_load _ _ _ G) as [z ->];exists z;exact G.
Qed.
Lemma chosen s r t : evaluate (choose,s)=(r,t) -> stays r ->
 exists v z,gives s direction v /\ gives s (get (off v)) z.
Proof.
 intros E R;unfold choose in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s direction) as [[[w]| | ]|] eqn:A;try (injection E as U _;subst;contradiction).
 exists w. unfold off. destruct (negb _) in E |- *;destruct (assigned _ _ _ _ E R) as [z Z];exists z;split;assumption.
Qed.
Lemma selected m s w b r t :
 has n w s -> evaluate (Link.select m,start s b)=(r,t) -> stays r ->
 Link.valid m s /\ exists v z,gives (middle m s b w) direction v /\ gives (middle m s b w) (get (off v)) z.
Proof.
 intros A E R;destruct m;[|split;[intros D;discriminate D|exact (chosen _ _ _ E R)]].
 unfold Link.select in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 pose proof (WordData.var _ _ _ (store _ _ b A)) as Q. unfold gives in Q;rewrite Q in E.
 destruct (is_valid_value _ _ _ _) eqn:J in E;[|injection E as U _;subst;contradiction].
 split;[|exact (chosen _ _ _ E R)]. intro P.
 unfold is_valid_value,lookup_kvar in J |- *;cbn [start set_var set_locals dec_clock set_clock locals] in J.
 rewrite FLOOKUP_UPDATE in J. destruct (decide _) in J;[discriminate|exact J].
Qed.
Definition hit m := turn guard (trace m).
Lemma read m s t w : has n w s -> hit m s t -> Link.valid m s /\ exists b z,arc m s w b z.
Proof.
 intros A [G [r [E R]]].
 unfold trace in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval (dec_clock s) (get 24)) as [y|] eqn:F;[|injection E as U _;subst;contradiction].
 destruct (scalar_load _ _ _ F) as [b ->].
 destruct (bool_decide (One=shape_of (ValWord b))) in E;[|injection E as U _;subst;contradiction].
 change ((let '(v,u):=evaluate (Seq (If (check m) Break panLang.Skip) (Link.select m),start s b) in
   (v,close s u))=(r,t)) in E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,evaluate_unfold in E.
 cbn [evaluate_body] in E.
 destruct (eval (start s b) (check m)) as [[[l]| | ]|] eqn:L;try (injection E as U _;subst;contradiction).
 destruct (negb _) eqn:B in E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E;
 [injection E as U _;subst;contradiction|].
 destruct (evaluate (Link.select m,_)) as [g u] eqn:X. injection E as H _;subst g.
 destruct (selected _ _ _ _ _ _ A X R) as [Q [v [z [D C]]]].
 split;[exact Q|]. exists b,z;split;[exact F|split;[exists l|exists v];split;assumption].
Qed.

Lemma shape m s t w : has n w s -> hit m s t ->
 exists b z,arc m s w b z /\ t=close s (edge (middle m s b w) z).
Proof.
 intros A H. destruct (read _ _ _ _ A H) as (P&b&z&G). exists b,z;split;[assumption|].
 destruct H as [_ (r&E&R)]. rewrite (execute m s w b z A P G) in E.
 injection E as _ U;symmetry;exact U.
Qed.
