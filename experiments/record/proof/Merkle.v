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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Buffers Ceiling Estimate Foundation Bindings PairInput Halve Under Depth.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import FlowCheck BufferCost.
Definition buf := strlit "buf".
Definition leaf_addr := Op Add [ref buf;Panop Mul [ref j;lit 64]].
Definition pair_guard := Cmp Less (ref j) (ref half).
Definition pair_work y z :=
 Seq (Call (Some (None,None)) pairName [leaf_addr;y;z])
 (Assign Local j (Op Add [ref j;lit 1])).
Lemma address_step y z : shifts (pair_work y z) leaf_addr 64.
Proof.
 apply (sum_shifts _ _ _ 0 (1*64)).
 - apply fixed_var;reflexivity.
 - apply (mul_shifts _ _ 1 64),shift_var;reflexivity.
Qed.
Lemma priced_pairs y z :
 bound (While pair_guard (pair_work y z)) (slots 64*(1+(1+0+0))).
Proof.
 apply (affine _ _ leaf_addr 64).
 - unfold hi;lia.
 - apply Access.prefix,pair_first.
 - apply address_step.
 - apply Mapped.chain;[apply direct;[exact priced_sha256_pair|exact I]|apply leaf;exact I].
Qed.
Definition tierTicks := 63*(1+slots 64*(1+(1+0+0))).
Lemma all_tiers y z :
 bound (While more (tier (While pair_guard (pair_work y z)))) tierTicks.
Proof. unfold tierTicks. apply tier_bound;[reflexivity|apply priced_pairs]. Qed.
Definition smalls := pair dn target.
Lemma scope x sh f xs p a b : callee f a -> x<>dn -> x<>target ->
 under smalls p b -> under smalls (DecCall x sh f xs p) (1+a+b).
Proof.
 intros A X Y. apply scope_under;[exact A|].
 intros s t v [L D];split;apply kept;assumption.
Qed.
Lemma scope_var x sh e p b : x<>dn -> x<>target ->
 under smalls p b -> under smalls (Dec x sh e p) b.
Proof.
 intros X Y. apply (define_under _ smalls). intros s v [L D] E.
 split;[apply (kept _ _ s s v X L)|apply (kept _ _ s s v Y D)].
Qed.
Lemma pass p q a b : bound p a ->
 motion unitUp dn p=Some false -> motion unitUp target p=Some false ->
 under smalls q b -> under smalls (Seq p q) (a+b).
Proof.
 intros A D T. apply then_under;[exact A|]. intros s u H L E. exact (preserve _ _ _ _ _ D T L E).
Qed.
Lemma enter_tail p b : under (pair d target) p b ->
 under smalls (Dec d One (ref dn) p) b.
Proof.
 intro A. eapply define_under;[|exact A]. intros s v [(w&W&L) Y] E.
 change (eval s (ref dn)=Some (ValWord w)) in W. rewrite W in E. injection E as E;subst v.
 split;[apply written;exists w;auto|apply (kept _ _ s s);[discriminate|exact Y]].
Qed.
Definition merklePrice := 131+(33+(1+0+(1+2+((1+bufferTicks)+((1+bufferTicks)+
 (tierTicks+(63*(1+(1+0+0))+(33+(1+0+0))))))))).
Definition treeName := strlit "merkleize".
Theorem price : bound (routine guestFn_merkleize) merklePrice.
Proof.
 cbn [routine guestFn_merkleize body]. unfold merklePrice.
 apply price_prelude.
 apply pass;[apply (estimate_sound _ foundation_ok);reflexivity|reflexivity|reflexivity|].
 apply scope;[exact priced_heap_mark|discriminate|discriminate|].
 apply scope_var;[discriminate|discriminate|].
 apply scope;[exact priced_alloc|discriminate|discriminate|].
 apply pass;[apply direct;[exact copy_cost|exact I]|reflexivity|reflexivity|].
 apply pass;[apply direct;[exact zero_costs|exact I]|reflexivity|reflexivity|].
 apply scope_var;[discriminate|discriminate|].
 apply pass;[apply all_tiers|reflexivity|reflexivity|].
 apply enter_tail.
 intros s C D. rewrite evaluate_unfold;cbn [evaluate_body]. rewrite fix_clock_evaluate.
 match goal with |- context[evaluate (While _ ?p,s)] =>
    pose proof (finish_cost p (1+0+0) eq_refl eq_refl
       ltac:(apply (estimate_sound _ foundation_ok);reflexivity) s C D) as L
 end.
 destruct (evaluate (While _ _,s)) as [[r|] t] eqn:E;cbn [snd] in *;[lia|].
 match goal with |- context[evaluate (?p,t)] =>
   pose proof (estimate_sound _ foundation_ok p (33+(1+0+0)) eq_refl t
      (proper_end _ _ _ _ E C)) as B
 end. lia.
Qed.
Theorem cost : callee treeName merklePrice.
Proof. exact (as_callee _ _ _ code_merkleize price). Qed.
Eval vm_compute in (slots 64,tierTicks,merklePrice).
