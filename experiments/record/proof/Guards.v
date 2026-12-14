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
From Candidate.Round Require Import Mapped Charge Contract Invoke Iteration BlockCode Scan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import Propagate InputGuard.
Implicit Types (Q T:Next) (R S:Result) (e:exp 64).
Definition terminal f :=
 forall (args:list (v 64)) p loc ret, lookup_code installed f args=Some (p,(loc,ret)) ->
 @no_value HostMemory p.
Lemma stop f a s xs b Q R : proper s -> terminal f -> callee f a -> 1+a<=b ->
 cert s (Call (Some (None,None)) f xs) b Q R.
Proof.
 intros C F H L. apply (priced_step _ _ (1+a));[apply direct;[exact H|exact I]|exact C|exact L|].
 intros r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite (proj1 C) in E. destruct (OPT_MMAP _ _) as [args|];[|injection E as U V;subst;exact I].
 destruct (lookup_code _ _ _) as [[q [loc ret]]|] eqn:G;[|injection E as U V;subst;exact I].
 destruct (clock s=?0);[injection E as U V;subst;exact I|]. rewrite fix_clock_evaluate in E.
 destruct (evaluate (q,_)) as [[[| | | |v| | ]|] u] eqn:B;
 try (injection E as U V;subst;exact I).
 exfalso;exact (F _ _ _ _ G _ _ _ B).
Qed.
Definition failName := strlit "rlp_fail".
Definition panic := strlit "trap_with".
Lemma fail_code : terminal failName.
Proof.
 intros args p loc ret L. unfold lookup_code,failName in L. rewrite code_rlp_fail in L.
 change (binding guestFn_rlp_fail) with
  (Some ([(strlit "code",One)],(routine guestFn_rlp_fail,One))) in L.
 cbn beta iota in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q U K;subst. intros s v t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (FLOOKUP _ _);[|discriminate E]. destruct (eval _ _);try discriminate E.
 destruct (_ && _)%bool;discriminate E.
Qed.
Lemma no_rlp s xs b Q R : proper s -> 1<=b ->
 cert s (Call (Some (None,None)) failName xs) b Q R.
Proof.
 intros C K. apply (stop _ 0);[exact C|exact fail_code|apply (basic_ok _ _);vm_compute;reflexivity|exact K].
Qed.
Lemma guard s e p q b Q R k : Contract.test s e k ->
 (forall T S,cert s p b T S) ->
 (k=false -> cert s q b Q R) ->
 cert s (Seq (If e p Skip) q) b Q R.
Proof. intros E F H. eapply cases;[exact E|intros;apply F|exact H]. Qed.
Lemma ignore s e p q b Q R :
 (forall T S,cert s p b T S) -> cert s q b Q R ->
 cert s (Seq (If e p Skip) q) b Q R.
Proof.
 intros H K r t E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 rewrite fix_clock_evaluate in E. rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|];try (injection E as U V;subst;split;[lia|exact I]).
 destruct (negb _).
 - destruct (evaluate (p,s)) as [[z|] u] eqn:G.
   + injection E as U V;subst;exact (H Q R _ _ G).
   + exact (False_rect _ (proj2 (H never R _ _ G))).
 - rewrite evaluate_unfold in E. cbn [evaluate_body] in E. exact (K _ _ E).
Qed.
