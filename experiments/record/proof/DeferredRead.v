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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Iteration Foundation Payload WordData Static RlpScan Unchecked RlpPrices MoreCode.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Definition local_to e x :=
 forall s v t,eval (set_var x v (set_locals (locals s) t)) e=eval s e.
Lemma variable x y : x<>y -> local_to (ref y) x.
Proof.
 intros D s v t. cbn [eval ref set_var set_locals locals].
 rewrite FLOOKUP_UPDATE. destruct (decide _);congruence.
Qed.
Lemma constant x w : local_to (panLang.Const w) x.
Proof. intros s v t;reflexivity. Qed.
Lemma sum x e f : local_to e x -> local_to f x -> local_to (Op Add [e;f]) x.
Proof. intros E F s v t. cbn [eval OPT_MMAP]. rewrite E,F;reflexivity. Qed.
Lemma product x e f : local_to e x -> local_to f x -> local_to (Panop Mul [e;f]) x.
Proof. intros E F s v t. cbn [eval OPT_MMAP]. rewrite E,F;reflexivity. Qed.
Lemma field x k e : local_to e x -> local_to (RField k e) x.
Proof. intros E s v t. cbn [eval]. rewrite E;reflexivity. Qed.
Lemma past_call x sh f xs p e : local_to e x -> touch p e -> touch (DecCall x sh f xs p) e.
Proof.
 intros Z A s P r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (OPT_MMAP _ _) as [args|];[|injection E as U V;subst;contradiction].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|];[|injection E as U V;subst;contradiction].
 destruct (clock s=?0);[injection E as U V;subst;contradiction|].
 rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |a| | ]|] u] eqn:G;try (injection E as U V;subst;contradiction).
 destruct (_ && _)%bool;[|injection E as U V;subst;contradiction].
 destruct (evaluate (p,_)) as [z l] eqn:H. injection E as U V;subst r t.
 destruct (A (set_var x a (set_locals (locals s) u)) (proper_end _ _ _ _ G P) _ _ H R) as (w&B&D). rewrite Z in B. exists w;auto.
Qed.
Lemma past_dec x sh y p e : local_to e x -> touch p e -> touch (Dec x sh y p) e.
Proof.
 intros Z A s P r t E R. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s y) as [v|];[|injection E as U V;subst;contradiction].
 destruct (bool_decide _);[|injection E as U V;subst;contradiction].
 destruct (evaluate (p,_)) as [z l] eqn:H. injection E as U V;subst r t.
 destruct (A (set_var x v s) P _ _ H R) as (w&B&D).
 exists w;split;[|assumption]. rewrite <- (Z s v s). exact B.
Qed.
Lemma point x a i k : x<>a -> x<>i -> local_to (pointer a i k) x.
Proof. intros;apply sum;[apply variable|apply product;[apply variable|apply constant]];assumption. Qed.
Lemma stride e p a i k b : 0<k<=hi -> touch p (pointer a i k) ->
 motion unitUp a p=Some false -> motion unitUp i p=Some true -> bound p b ->
 bound (While e p) (slots k*(1+b)).
Proof.
 intros L A X I. apply (affine _ _ _ _ _ L A (point_step _ _ _ _ X I)).
Qed.
Definition slicedPrice := 1+countTicks+(1+2+(slots 16*(1+(1+10+0))+0)).
Theorem slices : callee (strlit "rlp_list_to_slices") slicedPrice.
Proof.
 eapply as_callee;[exact code_rlp_list_to_slices|]. cbn [routine guestFn_rlp_list_to_slices body].
 unfold slicedPrice. apply Charge.after;[exact priced_count|].
 apply Charge.after;[exact priced_alloc|]. do 2 apply Mapped.bind.
 apply Mapped.chain;[|apply leaf;exact I].
 eapply (stride _ _ (strlit "arr") ix 16);[unfold hi;lia| |reflexivity|reflexivity|].
 - apply past_call;[apply point;discriminate|].
   apply Access.prefix,word_write. intros s v E;exact (operator _ _ _ _ E).
 - apply Charge.after;[exact Unchecked.cost|]. derive parsed_ok.
Qed.
Eval vm_compute in slicedPrice.
