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
From Candidate.Round Require Import Mapped Charge Progress Affine Access WordData Under Progressive Cyclic HeaderRange BlockCode Foundation Buffers Static SliceScan Compressions.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Definition sized := small lim 256.
Definition looping := tracked ix lim 256.
Lemma set_i s j v : j<=256 -> sized s -> eval s (lit j)=Some v ->
 looping (set_var ix v s).
Proof.
 intros U L E. injection E as E;subst v. split.
 - apply (HeaderRange.known _ j);[assumption|lia].
 - apply fresh;[discriminate|assumption].
Qed.
Lemma reset_i s t : proper s -> sized s ->
 evaluate (Assign Local ix (lit 1),s)=(None,t) -> looping t.
Proof.
 intros C H E. rewrite evaluate_unfold in E;cbn [evaluate_body eval lit] in E.
 destruct (is_valid_value _ _ _ _);[|discriminate E]. injection E as E;subst t.
 exact (set_i s 1 _ ltac:(lia) H eq_refl).
Qed.
Definition headerLoop := 1+166020818991409258535+(0+(1+kPrice+0)).
Definition parentLoop := 1+bufferTicks+(N.max 0 0+0).
Definition price :=
 1+2+(1+2+(256*(1+headerLoop)+(0+(256*(1+parentLoop)+0)))).
Theorem headers : callee (strlit "validate_headers") price.
Proof.
 eapply as_callee;[exact code_validate_headers|].
 cbn [routine guestFn_validate_headers body]. unfold price.
 apply (gate lim 256);[lia|].
 apply scope_under;[exact priced_alloc|intros s t v H;apply fresh;[discriminate|exact H]|].
 apply scope_under;[exact priced_alloc|intros s t v H;apply fresh;[discriminate|exact H]|].
 apply (define_under _ looping);[intros s v;apply (set_i _ 0);lia|].
 apply (sequence _ sized).
 - apply (limited ix lim);[lia|vm_compute;reflexivity|vm_compute;reflexivity|derive sliced_ok].
 - intros s t C [_ L] E. refine (keep lim 256 s None t _ _ L E I);vm_compute;reflexivity.
 - apply (sequence _ looping);[apply forget,leaf;exact I|exact reset_i|].
   apply (sequence _ (fun _=>True));[|auto|apply forget,leaf;exact I].
   apply (limited ix lim);[lia|vm_compute;reflexivity|vm_compute;reflexivity|derive sliced_ok].
Qed.
Eval vm_compute in (price,headerLoop,parentLoop).
