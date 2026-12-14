From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem panProps.
From Candidate Require Import Body.
Open Scope N_scope.
From InitE.Guest Require Import Ast.
From Candidate Require Import Guard.
From Candidate Require Import Source Guest CertificateTable Events.
Open Scope hol_string_scope.
From Candidate Require Import Witness Scalar Counter Frame Caps.
From Candidate Require Import Gas Loops Motion ReachGuard Credits RankCost StrideBound StrideCorrect.
From Candidate Require Import InputCopy InputLoop OutputCode.
From Candidate Require Import MotionProof BufferCost DynCost InferPrice PhaseTable ParseCost.
From Candidate Require Import LogicShell KeccakInit.
From Candidate Require Import MainCost PrefixCost ParseBreak.
From Candidate Require Import BeforeMain GenericCall.
From Candidate Require Import OffsetCheck InputGuard.
From Candidate Require Import OffsetCall FixedPass FixedTable.
From Galette.cakeml.semantics Require Import ast.
Import panLang.
From Candidate Require Import FlowCheck ReadLength.
From Candidate Require Import SplitList.
From Candidate Require Import Propagate.
From Candidate Require Import CountReturn.
From Candidate Require Import LengthBound.
Definition bytesTicks := 4294967299.
Lemma bytes_code : FLOOKUP installed (strlit "decode_bytes_list")=binding guestFn_decode_bytes_list.
Proof. exact (eq_refl (binding guestFn_decode_bytes_list) <: FLOOKUP installed (strlit "decode_bytes_list")=binding guestFn_decode_bytes_list). Qed.
Local Opaque installed.
Section Price.
Context {F : Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Lemma through_result x sh f args p d (Q:v 64 -> Prop) a b :
 FLOOKUP installed f=binding d ->
 @Cost F installed (routine d) a ->
 @post F (fun _=>True) (routine d) Q ->
 (forall s v, code s=installed -> Q v -> FLOOKUP (locals s) x=Some v ->
  clock s<=b+clock (snd (evaluate (p,s)))) ->
 @Cost F installed (DecCall x sh f args p) (1+a+b).
Proof.
 intros D A B C s H. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (OPT_MMAP _ _) as [vs|];[|cbn [snd];lia].
 rewrite H. destruct (lookup_code installed _ vs) as [[q [lc ret]]|] eqn:K;[|cbn [snd];lia].
 destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
 assert (R:q=routine d).
 { unfold lookup_code in K. rewrite D in K. destruct d;cbn [binding] in K;try discriminate K.
   destruct (_ && _)%bool in K;[|discriminate K]. injection K as G J L;subst;reflexivity. }
 subst q. rewrite fix_clock_evaluate. specialize (A (set_locals lc (dec_clock s)) H).
 destruct (evaluate (routine d,_)) as [[[| | | |v| | ]|] u] eqn:T;
 cbn [snd clock set_locals dec_clock set_clock] in A;
 try (cbn [clock snd empty_locals set_locals];lia).
 destruct (_ && _)%bool;[|cbn [snd];lia].
 assert (J : code u=installed) by exact (same_code _ _ _ _ _ T H).
 specialize (B _ _ _ I T).
 match goal with |- context[evaluate (p,?z)] =>
    assert (V:FLOOKUP (locals z) x=Some v) by
      (cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide (x=x));[reflexivity|contradiction]);
    specialize (C z v J B V);destruct (evaluate (p,z))
 end. cbn [snd clock set_var set_locals] in *;lia.
Qed.
Theorem byte_lists : @Cost F installed (routine guestFn_decode_bytes_list) bytesTicks.
Proof.
 change bytesTicks with (1+listTicks+maxList*2). cbn [routine guestFn_decode_bytes_list body].
 eapply through_result;[exact list_code|exact split_cost|exact bounded_output|].
 intros s v C (a&w&->&L) H. exact (byte_tail s a w C H L).
Qed.
End Price.
