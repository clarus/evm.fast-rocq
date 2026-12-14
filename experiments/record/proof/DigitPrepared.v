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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Contract Invoke Iteration Cyclic Affine ZeroProduct ZeroCalls Carried DigitFlow DigitStore DigitOut DigitLength LastDigit DigitBounds DigitCall DigitMemory DigitState DigitBefore Progressive AtCall MoreCode Static SliceScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Implicit Types (a w:word 64).
Definition start n : exp 64 := Op Add [Var Global ws;lit n].
Definition prepare p := Dec dq One (start 216) (Dec dr One (start 352) (Dec vp One (start 560) p)).
Lemma workspace p b :
 (forall a,under (invariant a) p b) -> under input (prepare p) b.
Proof.
 intros A;unfold prepare.
 eapply (define_under _ (fun s=>input s /\ exists a,anchor a s /\ has dq (plus a 216) s)).
 - intros s v I E. split;[apply new_input;[discriminate|discriminate|discriminate|assumption]|].
   destruct (operator _ _ _ _ E) as [w ->].
   apply sum_eval in E as (a&x&H&B&->). injection B as B;subst x.
   exists a;split;[exact H|apply WordData.local].
 - eapply (define_under _ (fun s=>input s /\ exists a,anchor a s /\ has dq (plus a 216) s /\ has dr (plus a 352) s)).
   + intros s v [I (a&H&Q)] E;split;[apply new_input;[discriminate|discriminate|discriminate|assumption]|].
     pose proof (WordData.add s (Var Global ws) _ a _ H (lit_ok s 352)) as D.
     change (eval s (start 352)=Some (V (plus a 352))) in D. rewrite D in E;injection E as E;subst v.
     exists a;split;[exact H|split;[apply fresh_scope;[discriminate|exact Q]|apply WordData.local]].
   + eapply (define_under _ (fun s=>exists a,invariant a s)).
     * intros s v [I (a&H&Q&R)] E.
       pose proof (WordData.add s (Var Global ws) _ a _ H (lit_ok s 560)) as D.
       change (eval s (start 560)=Some (V (plus a 560))) in D. rewrite D in E;injection E as E;subst v.
       exists a;split;[|apply new_input;[discriminate|discriminate|discriminate|assumption]].
       split;[exact H|split;[apply fresh_scope;[discriminate|exact Q]|split;[apply fresh_scope;[discriminate|exact R]|apply WordData.local]]].
     * intros s C (a&X). exact (A a s C X).
Qed.
Definition initial a n m s := anchor a s /\ has vp (plus a 560) s /\
 has mm (W m) s /\ has lim (W n) s /\ leading a n s /\ n<=m<=8.
Definition fast b := forall a n m,under (initial a n m) (routine guestFn_divmnu) b.
Lemma divide a b e f g : fast b ->
 demand (passed a) DigitCall.name [e;f;g;ref leftLen;ref vp;ref lim] b.
Proof.
 intros K s C [[[P [_ [_ V0]]] (n&m&N&M&B&U)] D] args p loc ret E L.
 rewrite (numeric _ _ _ N),(numeric _ _ _ M),!natural in D by (unfold leading in *;lia).
 cbn [OPT_MMAP] in E. unfold has in M,N,V0. cbn [ref eval] in E;rewrite M,N,V0 in E.
 destruct (eval s e),(eval s f),(eval s g);try discriminate E. injection E as E;subst args.
 unfold lookup_code,DigitCall.name in L;rewrite code_divmnu in L.
 cbn [binding guestFn_divmnu] in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q T R;subst. eapply K with (a:=a) (n:=n) (m:=m);[exact C|].
 split;[exact P|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact B|lia]]]]].
Qed.
Definition bill b := 1+(9+(9+(16+(1+(0+(8+((1+b)+1))))))).
Theorem compute b : fast b -> under input (routine guestFn_digits_divmod) (bill b).
Proof.
 intros F;cbn [routine guestFn_digits_divmod body]. unfold bill.
 apply workspace. intros a.
 eapply (DigitFlow.track _ (seeded a));[Static.derive sliced_ok|apply produced|].
 eapply DigitFlow.called with (a:=8) (Q:=known a) (S:=fun s=>LastDigit.answer s (plus a 560)).
 - intros s C [[_ [_ [_ X]]] _]. apply LastDigit.aim;[assumption|exact X|apply lit_ok].
 - intros s t v _;apply heads.
 - eapply DigitFlow.called with (a:=8) (Q:=counts a) (S:=response).
   + intros s C H;apply second with (a:=a);assumption.
   + intros s t v _;apply pair.
   + eapply (define_under _ (counts a));[intros;apply after_i;assumption|].
     eapply (DigitFlow.track _ (counts a));[Static.derive sliced_ok| |].
     * apply (renew a dq 16 216);[discriminate|lia|lia|intros s [_ [Q _]];exact Q].
     * eapply (DigitFlow.track _ (passed a));[Static.derive sliced_ok|apply guard_pass|].
       eapply (DigitFlow.track _ (passed a));[Static.derive sliced_ok|apply preserve;[reflexivity|reflexivity|apply reset]|].
       eapply (DigitFlow.track _ (passed a));[Static.derive sliced_ok| |].
       -- apply preserve;[reflexivity|reflexivity|apply (renew a dr 8 352);[discriminate|lia|lia|intros s [_ [_ [R _]]];exact R]].
       -- eapply (sequence _ (fun _=>True));[apply AtCall.direct;[apply divide;assumption|exact I]|auto|apply forget;Static.derive sliced_ok].
Qed.
