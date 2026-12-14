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
From Candidate.Round Require Import Mapped Charge Progress.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Galette.cakeml.semantics Require Import ast.
From Candidate Require Import FlowCheck.
Import panLang.
Definition ref a := Var Local a : exp 64.
Definition lit n := panLang.Const (n2w n) : exp 64.
Definition cur := strlit "cur".
Definition half := strlit "half".
Definition j := strlit "j".
Definition halve := panLang.Shift Lsr (ref cur) (lit 1).
Definition more := Cmp Less (lit 1) (ref cur).
Definition tier p := Dec half One halve (Dec j One (lit 0)
 (Seq p (Assign Local cur (ref half)))).
Lemma positive s : enabled more s ->
 exists w, has cur w s /\ number cur s=w2n w /\ 1<w2n w<2^63.
Proof.
 intros H. destruct (ReachGuard.test true (lit 1) (ref cur) _ H) as (x&w&X&W&D).
 injection X as X;subst x. exists w. split;[exact W|].
 change (has cur w s) in W. unfold has in W. unfold number. rewrite W. split;[reflexivity|].
 unfold ReachGuard.index in D. change (9223372036854775809 <
   if 9223372036854775808 <=? w2n w then w2n w - 9223372036854775808
   else w2n w + 9223372036854775808) in D.
 pose proof (w2n_lt w) as A. change (w2n w < 2^64) in A.
 destruct (_ <=? _) eqn:B;[apply N.leb_le in B|apply N.leb_gt in B];lia.
Qed.
Lemma shr s w : has cur w s ->
 eval s halve = Some (ValWord (word_lsr w 1)).
Proof. intros H. unfold has in H;cbn [halve ref lit eval]. rewrite H. reflexivity. Qed.
Lemma descending p : motion unitUp half p=Some false ->
 forall s w, has cur w s -> forall r t, evaluate (tier p,s)=(r,t) -> stays r ->
 has cur (word_lsr w 1) t.
Proof.
 intros A s w W r t E R.
 unfold tier in E. rewrite evaluate_unfold in E. cbn [evaluate_body] in E.
 rewrite (shr _ _ W) in E. destruct (bool_decide _);[|injection E as U V;subst;contradiction].
 destruct (evaluate (Dec _ _ _ _,_)) as [u t1] eqn:G. injection E as L T;subst r t.
 apply after_scope;[discriminate|].
 rewrite evaluate_unfold in G;cbn [evaluate_body eval lit] in G.
 destruct (bool_decide _);[|injection G as U V;subst;contradiction].
 destruct (evaluate (Seq _ _,_)) as [v t2] eqn:J. injection G as L T;subst u t1.
 apply after_scope;[discriminate|].
 rewrite evaluate_unfold in J;cbn [evaluate_body] in J. rewrite fix_clock_evaluate in J.
 destruct (evaluate (p,_)) as [z t3] eqn:K.
 assert (Y:Motion.returns z).
 { destruct z as [a|];[injection J as V T;subst;destruct a;try contradiction;exact I|exact I]. }
match type of K with evaluate (_,?st)=_ => destruct (MotionProof.sound unitUp half p _ A (word_lsr w 1) st _ _ ltac:(reflexivity) K Y)
   as [-> M] end.
 change (has half (word_lsr w 1) t3) in M.
 rewrite evaluate_unfold in J;cbn [evaluate_body ref eval] in J.
 unfold has in M. rewrite M in J. destruct (is_valid_value _ _ _ _) in J;
   [|injection J as U V;subst;contradiction].
 injection J as V T;subst;reflexivity.
Qed.
Lemma log_shr (w:word 64) : 1<w2n w ->
 N.log2 (w2n (word_lsr w 1)) < N.log2 (w2n w).
Proof.
 intros L. pose proof (N.log2_spec (w2n w) ltac:(lia)) as [_ B].
 rewrite N.pow_succ_r' in B.
 rewrite word_lsr_n2w_div,w2n_n2w. change (dimword 64) with (2^64).
 pose proof (w2n_lt w) as A. change (w2n w<2^64) in A.
 rewrite N.mod_small by lia. apply N.log2_lt_pow2;lia.
Qed.
Lemma rank_tier p : motion unitUp half p=Some false ->
 rank more (tier p) (fun s=>N.log2 (number cur s)) 63.
Proof.
 intros A. split.
 - intros s P. unfold number.
   destruct (FLOOKUP _ _) as [[[w]| | ]|];try (vm_compute;congruence).
   pose proof (w2n_lt w) as B. change (w2n w<2^64) in B.
   destruct (N.eq_dec (w2n w) 0) as [->|H];[vm_compute;congruence|].
   apply N.log2_lt_pow2 in B;lia.
 - intros s C H. destruct (positive _ H) as (w&W&K&[L U]).
   rewrite K. pose proof (log_shr w L) as D. split;[lia|].
   intros r u E R. pose proof (descending _ A (dec_clock s) w W _ _ E R) as V.
   unfold number,has in *. rewrite V. exact D.
Qed.
Lemma tier_bound p b : motion unitUp half p=Some false -> bound p b ->
 bound (While more (tier p)) (63*(1+b)).
Proof.
 intros M A. apply (repeat_cost _ _ _ _ _ (rank_tier _ M)).
 apply Mapped.bind,Mapped.bind. rewrite <- (N.add_0_r b) at 1.
 apply Mapped.chain;[exact A|apply leaf;exact I].
Qed.
