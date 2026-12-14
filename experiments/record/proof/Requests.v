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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Halve Estimate Under Sweep RecordWrites Payload SelectKind Bindings Foundation Progressive.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Definition tailTicks := 1+2255109459169+(1+0+0).
Definition listTicks := 1+0+(1+2+(slots 32*(1+iteration)+tailTicks)).
Lemma scoped m x sh f xs p a b : callee f a -> x<>kind ->
 under (at_kind m) p b -> under (at_kind m) (DecCall x sh f xs p) (1+a+b).
Proof.
 intros A D. apply scope_under;[exact A|].
 intros s t v H. exact (fresh_scope _ _ (n2w m) (set_locals (locals s) t) _ D H).
Qed.
Theorem priced_list m : m<=4 -> under (at_kind m) (routine guestFn_htr_request_list) listTicks.
Proof.
 intros M. cbn [routine guestFn_htr_request_list body]. unfold listTicks.
 apply scoped;[exact priced_heap_mark|discriminate|].
 apply scoped;[exact priced_alloc|discriminate|].
 apply (define_under _ (at_kind m)).
 - intros s v I E. apply fresh_scope;[discriminate|exact I].
 - apply (sequence _ (fun _=>True));[exact (loop_price m M)|auto|].
   apply forget,(estimate_sound _ leaves_ok);reflexivity.
Qed.
Lemma known_call f xs b :
 (forall s args p loc ret,proper s -> OPT_MMAP (eval s) xs=Some args ->
    lookup_code installed f args=Some (p,(loc,ret)) ->
    clock s<=1+b+clock (snd (evaluate (p,set_locals loc (dec_clock s))))) ->
 bound (Call (Some (None,None)) f xs) (1+b).
Proof.
 intros H s C. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (OPT_MMAP _ _) as [args|] eqn:A;[|cbn [snd];lia].
 rewrite (proj1 C). destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:T;[|cbn [snd];lia].
 destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
 rewrite fix_clock_evaluate. specialize (H s args q loc ret C A T).
 destruct (evaluate (q,_)) as [[[| | | |v| | ]|] u];cbn [snd clock set_locals empty_locals] in *;try lia.
 destruct (negb _);cbn [snd clock set_locals empty_locals];lia.
Qed.
Definition listName := strlit "htr_request_list".
Lemma reprice a b c : a-1<=b+c -> a<=1+b+c.
Proof. lia. Qed.
Lemma list_call m a b c d : m<=4 ->
 bound (Call (Some (None,None)) listName [lit m;a;b;c;d]) (1+listTicks).
Proof.
 intros M. apply known_call. intros s args p loc ret C A L.
 cbn [OPT_MMAP lit eval] in A.
 destruct (eval s a) as [va|],(eval s b) as [vb|],(eval s c) as [vc|],(eval s d) as [vd|];
 try discriminate A.
 injection A as V;subst args.
 unfold lookup_code,listName in L. rewrite code_htr_request_list in L.
 change (binding guestFn_htr_request_list) with
 (Some ([(kind,One);(strlit "p",One);(lim,One);(strlit "sz",One);(strlit "out",One)],
         (routine guestFn_htr_request_list,One))) in L.
 cbn beta iota in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as Q U T;subst p loc ret.
 match goal with |- context[evaluate (_,?st)] =>
   pose proof (priced_list m M st C ltac:(reflexivity)) as J end.
 cbn [clock set_locals dec_clock set_clock] in J. exact (reprice _ _ _ J).
Qed.
Definition containerTicks := 18446746328819010785.
Definition requestsPrice := 1+0+(1+2+(5*(1+listTicks)+(1+containerTicks+(1+0+0)))).
Theorem price : bound (routine guestFn_htr_requests) requestsPrice.
Proof.
 cbn [routine guestFn_htr_requests body]. eapply relax.
 - eapply after;[exact priced_heap_mark|]. eapply after;[exact priced_alloc|].
   do 5 (eapply Mapped.chain;[apply list_call;lia|]).
   match goal with |- bound ?p _ => exact (estimate_sound _ leaves_ok p (1+containerTicks+(1+0+0)) eq_refl) end.
 - reflexivity.
Qed.
Theorem cost : callee (strlit "htr_requests") requestsPrice.
Proof. exact (as_callee _ _ _ code_htr_requests price). Qed.
Definition topTable :=
 freshPrice (freshPrice leaves (strlit "htr_payload") payloadPrice) (strlit "htr_requests") requestsPrice.
Lemma top_ok : menu topTable.
Proof. exact (insert _ _ _ (insert _ _ _ leaves_ok Payload.cost) cost). Qed.
Definition computed := Eval vm_compute in (estimate topTable (routine guestFn_htr_new_payload_request)).
Definition hashTicks := match computed with Some n=>n | None=>0 end.
Theorem hash_body : bound (routine guestFn_htr_new_payload_request) hashTicks.
Proof. apply (estimate_sound _ top_ok);vm_compute;reflexivity. Qed.
Theorem hash_cost : callee (strlit "htr_new_payload_request") hashTicks.
Proof. exact (as_callee _ _ _ code_htr_new_payload_request hash_body). Qed.
Eval vm_compute in (iteration,listTicks,requestsPrice,hashTicks).
