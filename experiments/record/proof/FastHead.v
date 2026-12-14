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
From Candidate.Round Require Import Mapped Charge Buffers Progress Affine WordData Under Contract Invoke Iteration Cyclic Progressive AtZero Carried DigitBounds DigitWindow DigitPrice DigitCall NormalCount ShiftMask DigitFlow DigitMemory DigitState DigitPrepared DigitHead BackFill Normalized TopRead Branches HeaderRange Correction ThreeTurns Static SliceScan DigitTurn.
Local Opaque installed ordinaryDomain.
Implicit Types (s t u:state 64 HostMemory) (p q:prog 64).
From Candidate Require Import GasBilling FlowCheck.
Import panLang.
Lemma estimate n m : 2<=n<=m -> m<=8 ->
 1+0+(0+(7+(7+((m-n+1)*(1+(0+(33+(3+(n+n))))+0)+(8+8)))))<=318.
Proof.
 intros L H.
 assert (J:(m-n+1)*(37+2*n) <= (8-n+1)*(37+2*n)) by (apply N.mul_le_mono_r;lia).
 assert (K:(8-n+1)*(37+2*n)<=7*(37+2*2)) by nia. nia.
Qed.
Lemma shift sh x y : Access.scalar (panLang.Shift sh x y).
Proof.
 intros s v E;cbn [eval] in E.
 destruct (eval s x) as [[[w]| | ]|],(eval s y) as [[[z]| | ]|];try discriminate E.
 destruct (wordLang.word_sh _ _ _);[injection E as E;subst v;eexists;reflexivity|discriminate E].
Qed.
Theorem cost : fast 318.
Proof.
 intros a n m. cbn [routine guestFn_divmnu body].
 do 2 (apply Branches.bind;[discriminate|discriminate|discriminate|]).
 change 318 with (N.max 272 318).
 apply Branches.gate.
 - Branches.ends.
 - eapply DigitWindow.widen;[DigitPrice.full_price|reflexivity].
 - intros L H. apply open_frame.
   eapply DigitWindow.widen.
   + eapply TopRead.work;[lia|].
     apply Normalized.price;[lia|lia|intros ? ?;apply Iteration.operator|apply shift|intros ? ?;apply Iteration.operator|intros ? ?;apply Iteration.operator|].
     apply DigitTurn.head;[discriminate|discriminate|discriminate|].
     eapply DigitTurn.main;[exact L|exact H|reflexivity|reflexivity|reflexivity|reflexivity| |].
     * eapply DigitTurn.track;[reflexivity|reflexivity|Static.derive sliced_ok|].
       do 5 (apply DigitTurn.dec;[discriminate|discriminate|]).
       eapply DigitTurn.track;[reflexivity|reflexivity|Static.derive sliced_ok|].
       apply DigitTurn.dec;[discriminate|discriminate|].
       eapply DigitTurn.few. DigitPrice.local_price.
     * DigitPrice.full_price.
   + rewrite ?N.max_0_r,?N.max_0_l;pose proof (estimate _ _ L H);nia.
Qed.
