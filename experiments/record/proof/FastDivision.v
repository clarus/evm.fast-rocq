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
From Candidate.Round Require Import Mapped Charge WordData Under Contract Invoke Iteration Progressive Access ZeroProduct ZeroCalls Carried DigitFlow DigitBounds DigitWindow DigitMemory DigitState DigitBatch AtCall DivideCode DigitPrepared FastHead Branches Static SliceScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition nz s := ~contains s db zero.
Definition placed s := nz s /\ exists w,has up w s.
Lemma passed e p s t : abrupt p -> evaluate (If e p Skip,s)=(None,t) ->
 s=t /\ Contract.test s e false.
Proof.
 intros A E;rewrite evaluate_unfold in E;cbn [evaluate_body] in E.
 destruct (eval s e) as [[[w]| | ]|] eqn:G;try discriminate E.
 unfold bool_decide in E. destruct (decide _) as [X|K].
 - subst w. change (evaluate (Skip,s)=(None,t)) in E;rewrite evaluate_unfold in E.
   injection E as E;subst t;split;[reflexivity|exact G].
 - exfalso;exact (A _ _ E).
Qed.
Lemma choose e p : abrupt p -> (forall s,contains s db zero -> Contract.test s e true) ->
 normal (fun _=>True) (If e p Skip) nz.
Proof.
 intros A D s t _ _ E. destruct (passed _ _ _ _ A E) as [<- C].
 intros Z. specialize (D s Z);unfold Contract.test in *;rewrite D in C;discriminate C.
Qed.
Lemma no_change e p : abrupt p -> normal nz (If e p Skip) nz.
Proof. intros A s t _ X E;rewrite <- (proj1 (passed _ _ _ _ A E));assumption. Qed.
Lemma other s x v : x<>db -> nz s -> nz (set_var x v s).
Proof. intros H A Z;apply A. unfold contains in Z;rewrite (Carried.other _ _ _ _ H) in Z;exact Z. Qed.
Lemma prepare s v e : nz s -> Access.scalar e -> eval s e=Some v -> placed (set_var up v s).
Proof.
 intros N S E. split;[apply other;[discriminate|assumption]|].
 destruct (S _ _ E) as [w ->];exists w;apply WordData.local.
Qed.
Lemma keep p : Carried.keeps db p -> motion unitUp up p=Some false -> normal placed p placed.
Proof.
 intros A M s t _ [N (w&H)] E;split.
 - unfold nz,contains. rewrite (A _ _ E);exact N.
 - exists w;eapply DigitFlow.remains;[exact M|exact H|exact E].
Qed.
Definition bill := DigitPrepared.bill 318.
Theorem eight : demand placed DigitBatch.name [ref up;lit 8;ref db] bill.
Proof.
 intros s C [N (w&U)] args p loc ret E L.
 cbn [OPT_MMAP lit eval ref] in E. unfold has in U;rewrite U in E.
 destruct (FLOOKUP (locals s) db) as [d|] eqn:F;try discriminate E.
 injection E as E;subst args.
 unfold lookup_code,DigitBatch.name in L;rewrite code_digits_divmod in L.
 cbn [binding guestFn_digits_divmod] in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q T R;subst. eapply DigitPrepared.compute;[exact FastHead.cost|exact C|].
 split;[reflexivity|split;[exists w;reflexivity|exists d;split;[reflexivity|]]].
 intros ->;apply N;exact F.
Qed.
Definition rate := 1+0+(0+(66+(1+(1+bill+1)))).
Theorem divmod : callee (strlit "u256_divmod") rate.
Proof.
 eapply as_callee;[exact code_u256_divmod|]. cbn [routine guestFn_u256_divmod body].
 apply Under.start. unfold rate; eapply DigitWindow.widen;[|].
 - eapply (DigitFlow.track _ nz);[Static.derive sliced_ok| |].
   + apply choose;[Branches.ends|]. intros s B. unfold contains,db in B.
     unfold Contract.test;cbn [eval OPT_MMAP];rewrite B;reflexivity.
   + eapply scope_under with (a:=0);[apply sliced_ok;vm_compute;reflexivity| |].
     * intros s t v H;apply other;[discriminate|exact H].
     * do 2 (eapply (DigitFlow.track _ nz);[Static.derive sliced_ok|apply no_change;Branches.ends|]).
       eapply (define_under _ placed);[intros;eapply prepare;[eassumption| |eassumption];intros ? ?;apply Iteration.operator|].
       eapply (DigitFlow.track _ placed);[Static.derive sliced_ok|apply keep;[conserve|reflexivity]|].
       eapply AtCall.priced;[exact eight|Static.derive sliced_ok].
 - reflexivity.
Qed.
Definition price := 1+rate.
Theorem division : callee (strlit "u256_div") price.
Proof.
 eapply as_callee;[exact code_u256_div|]. cbn [routine guestFn_u256_div body].
 unfold price. eapply relax;[eapply Charge.after;[exact divmod|apply leaf;exact I]|reflexivity].
Qed.
Definition math := freshPrice (freshPrice sliced (strlit "u256_divmod") rate)
 (strlit "u256_div") price.
Lemma math_ok : menu math.
Proof. unfold math. apply Charge.insert;[apply Charge.insert;[exact sliced_ok|exact divmod]|exact division]. Qed.
Eval vm_compute in price.
