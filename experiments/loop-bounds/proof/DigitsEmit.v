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
From Candidate.Round Require Import Mapped Charge Progress Affine Access Contract Invoke Iteration Guards WordData Meter FiniteWalk Scoped Cyclic SavedLists RecordIO Under HeapFlow LastDigit DigitLength DigitStore DigitOut DigitMemory DivideCode DivideData ZeroProduct ZeroCalls MoreCode .
From Candidate.VisitBounds Require Import Completion Unpack LocalExpr LocalRun LocalCall PolyCode PolyPure Quartet Buffer StoreFour ByteView LoopCases FrameFields CellVars WorldFlow Terminal NoEvmErr LocalKind DigitsArea DigitsScope DigitsWrite DigitsLoop DigitsDown DigitsCheck .
Local Opaque installed ordinaryDomain.
Implicit Types (s t u h:state 64 HostMemory) (p q:prog 64).
Implicit Types (r z:option (panSem.result 64)) (w a b:word 64).
From Candidate Require Import GasBilling FlowCheck.
From Stdlib Require Import List.
Import ListNotations panLang.
Local Open Scope N_scope.
Import WordData.
From Galette.HOL.src.combin Require Import combin.
Import asm panLang WordData.
Implicit Types (c d x y:word 64).
Implicit Types (m n:StoreMap).
Import Completion WordData FrameFields.
Implicit Types (key other:varname) (e expr arg:exp 64) (i j k len:N) (f:funname).
Implicit Types (base:word 64) (size count digit:N).
Import DigitsArea.
Implicit Types (L:Context).
Import DigitsScope WordData.
Import DigitsWrite.
Import DigitsLoop.
Import DigitsDown.
Import DigitsCheck.
Implicit Types (value resultv:panSem.v 64).

Definition emit base i:Context:=[(DigitOut.ptr,literal (plus base i))].
Lemma plus_offset base L e k i:gives_word base L e (plus base k)->
 gives_word base L (Op Add [e;lit i]) (plus base (k+i)).
Proof.
 intros M s A. rewrite <- Cyclic.append. apply WordData.add;[apply M,A|reflexivity].
Qed.
Lemma store base i:i+56<640->clean base (emit base i) (routine guestFn_u256_to_digits).
Proof.
 intros B. cbn [routine guestFn_u256_to_digits panLang.body].
 apply DigitsArea.seq;[boolean|eapply DigitsWrite.write;[idtac|get_value|single_value];lia|].
 do 7 (apply DigitsArea.seq;[boolean|eapply DigitsWrite.write;[idtac|eapply plus_offset;get_value|single_value];lia|]).
 apply DigitsScope.neutral;boolean.
Qed.
Lemma written base i s value v t :Buffer.area base 640->i+56<640->DigitMemory.anchor base s->proper s->
 from s DigitOut.name [V (plus base i);value] (Some (panSem.Return v)) t->
 patch base s t /\ (value<>ZeroProduct.zero->DigitStore.digits (plus base i) t).
Proof.
 intros Y B M P (p&l&ret0&L&E&T). unfold lookup_code,DigitOut.name in L;rewrite code_u256_to_digits in L.
 cbn [binding guestFn_u256_to_digits] in L.
 destruct (_ && _)%bool eqn:G in L;[|discriminate L].
 injection L as X I R;subst p l ret0.
 split.
 - match type of E with run _ ?u _ _ =>
    refine (store base i B u _ _ Y P _ E Logic.I) end.
   split;[exact M|]. intros key fact [H|H];[injection H as <- <-;reflexivity|contradiction].
 - intros D. apply Bool.andb_true_iff in G as [_ K];apply bool_decide_spec in K.
   assert (H:shape_of value=ZeroProduct.components).
   { cbn [params] in K. unfold ZeroProduct.components. repeat match goal with J : list.LIST_REL _ (_::_) _ |- _ => inversion J;clear J;subst end;cbn [snd] in *;congruence. }
   destruct (DigitOut.four_shape _ H) as (a&b&c&d&->).
   match type of E with run _ ?u _ _ =>
    exact (proj2 (proj2 (DigitOut.store u a b c d (plus base i) P eq_refl eq_refl D _ _ (proj1 E)))) end.
Qed.
Lemma size_ok s a v t :DigitStore.digits a s->from s DigitLength.name [V a;V (W 8)] (Some (panSem.Return v)) t->
 exists k,v=V (W k) /\ 1<=k<=8.
Proof.
 intros [_ (j&K&w&D&A)] (p&l&ret0&L&E&T). unfold lookup_code,DigitLength.name in L;rewrite code_digits_len in L.
 cbn [binding guestFn_digits_len] in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as X I R;subst p l ret0.
 match type of E with run _ ?u _ _ =>
 pose proof (proj2 (LastDigit.cost u a eq_refl eq_refl _ _ (proj1 E))) as H end.
 cbn [Contract.holds] in H. destruct H as [_ (i&->&B&[[U G]|[Y _]])].
 - exfalso;apply A. specialize (G j K). change (DigitStore.at_pos s a j (W 0)) in G.
   unfold DigitStore.at_pos in D,G. rewrite G in D;injection D;auto.
 - exists i;split;[reflexivity|lia].
Qed.
Lemma small s a k v t:k<=16->from s DigitLength.name [V a;V (W k)] (Some (panSem.Return v)) t->
 exists j,v=V (W j) /\ j<=16.
Proof.
 intros B (p&l&ret0&L&E&T). unfold lookup_code,DigitLength.name in L;rewrite code_digits_len in L.
 cbn [binding guestFn_digits_len] in L. destruct (_ && _)%bool in L;[|discriminate L].
 injection L as X I R;subst p l ret0.
 assert (Q:w2n (W k)<=16) by (rewrite natural by lia;exact B).
 match type of E with run _ ?u _ _ =>
 pose proof (proj2 (DigitLength.length_ok u 16 (ex_intro _ (W k) (conj eq_refl Q)) _ _ (proj1 E))) as H end.
 cbn [Contract.holds] in H. destruct H as (w&->&A). exists (w2n w);rewrite id_n;auto.
Qed.
