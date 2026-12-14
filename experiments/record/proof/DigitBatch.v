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
From Candidate.Round Require Import Mapped Charge Progress WordData Under Progressive HeaderRange DigitBounds DigitWindow DigitPrice AtCall DigitLength DivideCode DigitCall Static SliceScan.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Definition word8 := small mm 8.
Definition lengths := tracked mm lim 8.
Lemma first s t v : word8 s -> (exists t,answer 8 v t) ->
 lengths (set_var lim v (set_locals (locals s) t)).
Proof.
 intros M (u&w&->&B);split;[apply fresh;[discriminate|exact M]|exists w;split;[apply WordData.local|assumption]].
Qed.
Lemma second s t v : lengths s -> (exists t,answer 8 v t) ->
 both (set_var leftLen v (set_locals (locals s) t)).
Proof.
 intros [_ M] (u&w&->&B);split;[exists w;split;[apply WordData.local|assumption]|apply fresh;[discriminate|exact M]].
Qed.
Lemma range x y l p q a b : motion unitUp x p=Some false -> motion unitUp y p=Some false ->
 bound p a -> under (tracked x y l) q b -> under (tracked x y l) (Seq p q) (a+b).
Proof.
 intros A B H K. eapply then_under;[exact H| |exact K].
 intros s t _ [M N] E. split;[exact (HeaderRange.keep _ _ _ _ _ _ A M E I)|exact (HeaderRange.keep _ _ _ _ _ _ B N E I)].
Qed.
Lemma keep_range p q a b : motion unitUp leftLen p=Some false -> motion unitUp lim p=Some false ->
 bound p a -> under enough q b -> under enough (Seq p q) (a+b).
Proof.
 intros A B H K. eapply then_under;[exact H| |exact K]. intros s t _;apply stable;assumption.
Qed.
Definition bill := 1+(9+(9+(16+(1+(0+(8+((1+ticks 8)+1))))))).
Theorem compute : under word8 (routine guestFn_digits_divmod) bill.
Proof.
 cbn [routine guestFn_digits_divmod body]. unfold bill,word8.
 do 3 (apply small_dec;[discriminate|]).
 eapply small_seq;[reflexivity|apply forget;Static.derive sliced_ok|].
 eapply (AtCall.entered _ lengths _ _ _ _ _ 8 _ (answer 8));[|apply first|].
 - intros s P _;eapply DigitLength.aim;[exact P|apply lit_ok|apply N.le_refl].
 - eapply (AtCall.entered _ both _ _ _ _ _ 8 _ (answer 8));[|apply second|].
   + intros s P [(w&A&B) _];eapply DigitLength.aim;[exact P|exact A|exact B].
   + eapply (define_under _ both);[intros s v [M N] _;split;apply fresh;[discriminate|assumption|discriminate|assumption]|].
     eapply range;[reflexivity|reflexivity|Static.derive sliced_ok|].
     eapply (then_under _ enough);[Static.derive sliced_ok|intros s t _;apply passed|].
     do 2 (eapply keep_range;[reflexivity|reflexivity|Static.derive sliced_ok|]).
     eapply (sequence _ enough).
     * apply AtCall.direct;[apply divide|exact I].
     * intros s t _;apply stable;reflexivity.
     * apply forget;Static.derive sliced_ok.
Qed.
Definition name := strlit "digits_divmod".
Theorem eight x y : demand (fun _=>True) name [x;lit 8;y] bill.
Proof.
 intros s C _ args p loc ret E L.
 cbn [OPT_MMAP lit eval] in E. destruct (eval s x),(eval s y);try discriminate E. injection E as E;subst args.
 unfold lookup_code,name in L;rewrite code_digits_divmod in L.
 cbn [binding guestFn_digits_divmod] in L. destruct (_ && _)%bool;[|discriminate L].
 injection L as Q T R;subst. apply compute;[exact C|]. exists (W 8);split;reflexivity.
Qed.
Eval vm_compute in bill.
