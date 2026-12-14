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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Buffers CopySpan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import InputGuard Propagate.
Definition lead p := forall n s v t, proper s -> pos s 0 n -> 32<=n<2^64 ->
 evaluate (p,s)=(Some (panSem.Return v),t) ->
 reads s (Var Local dst) /\ n<2^35.
Lemma through k p q :
 @no_value HostMemory p -> @storeStep HostMemory k p -> touch p point ->
 motion unitUp dst p=Some false -> motion (Plus (n2w k)) ix p=Some true ->
 charge emptyTable p=Some 0 ->
 (k=32 \/ k=8) -> lead (Seq (While (chunk k) p) q).
Proof.
 intros A B T X Y Z D n s v t C P L E.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E. rewrite fix_clock_evaluate in E.
 destruct (evaluate (While _ _,s)) as [[r|] u] eqn:G.
 - injection E as R V;subst. exfalso;exact (no_loop _ _ A _ _ _ G).
 - destruct (written _ _ _ _ _ B T X Y Z ltac:(unfold hi;lia) C P ltac:(lia) (proj2 L) G) as [W N].
   split;[exact W|]. destruct D as [-> | ->].
   + change (n/32<=972029937) in N. lia.
   + change (n/8<=3888119742) in N. lia.
Qed.
Lemma regroup p q z : lead (Seq p (Seq q z)) -> lead (Seq (Seq p q) z).
Proof.
 intros H n s v t C P L E. eapply H;[exact C|exact P|exact L|].
 rewrite evaluate_unfold in E |- *;cbn [evaluate_body] in E |- *.
 rewrite fix_clock_evaluate in E |- *.
 rewrite evaluate_unfold in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
 destruct (evaluate (p,s)) as [[r|] u];[exact E|].
 rewrite evaluate_unfold;cbn [evaluate_body];rewrite fix_clock_evaluate;exact E.
Qed.
Lemma branch e p q : lead (Seq p q) -> lead q -> lead (Seq (If e p Skip) q).
Proof.
 intros A B n s v t C P L E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate,evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try discriminate E.
 destruct (negb _).
 - eapply A;[exact C|exact P|exact L|]. rewrite evaluate_unfold;cbn [evaluate_body].
   rewrite fix_clock_evaluate;exact E.
 - rewrite evaluate_unfold in E;cbn [evaluate_body] in E. exact (B _ _ _ _ C P L E).
Qed.
Lemma head_run p :
 lead p -> forall n s v t, proper s -> has lim (n2w n) s -> 32<=n<2^64 ->
 evaluate (Dec ix One (panLang.Const (n2w 0)) p,s)=(Some (panSem.Return v),t) ->
 reads s (Var Local dst) /\ n<2^35.
Proof.
 intros A n s v t C N L E. rewrite evaluate_unfold in E;cbn [evaluate_body eval] in E.
 destruct (bool_decide _);[|discriminate E].
 destruct (evaluate (p,_)) as [r u] eqn:G. injection E as R T;subst r.
 match type of G with evaluate (_,?st)=_ =>
   destruct (A n st v u C ltac:(split;[reflexivity|exact N]) L G) as [(w&W&M) B] end.
 split;[exists w;split;[exact W|exact M]|exact B].
Qed.
Theorem copy_result n s v t : proper s -> has lim (n2w n) s -> 32<=n<2^64 ->
 evaluate (routine guestFn_memcpy,s)=(Some (panSem.Return v),t) ->
 reads s (Var Local dst) /\ n<2^35.
Proof.
 revert n s v t. cbn [routine guestFn_memcpy body]. apply head_run.
 apply branch;[apply regroup;apply (through 32)|apply (through 8)].
 all: try reflexivity;try solve [left;reflexivity|right;reflexivity].
 all: try solve [repeat first [apply InputGuard.chain|apply Propagate.no_store|apply Propagate.no_byte|apply Propagate.no_assign]].
 all: try solve [repeat first [apply store_end|apply store_seq;[apply word_store || apply byte_store|]]].
 all: apply Access.prefix;first [apply word_write,scalar_load|apply byte_write].
Qed.
