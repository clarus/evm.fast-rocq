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
From Candidate Require Import DecodeList.
From Candidate Require Import Once.
From Candidate Require Import FirstFail.
From Candidate Require Import ListTotal.
From Candidate Require Import SmallHeader.
From Candidate Require Import HeaderCost.
From Candidate Require Import BoundedHeader FixedCode FixedTest.
Local Opaque installed.
Definition limit_bill f (xs:list (exp 64)) :=
 match xs with
 | [_;_;panLang.Const w;_] =>
    if decide (f=strlit "decode_bytes_list") then
      if w2n w <=? maxList then Some (bytes_fees (w2n w)) else None
    else None
 | _ => None end.
Definition with_limits (t:Table) f xs :=
 match limit_bill f xs with Some n=>Some n | _=> t f end.
Section Limits.
Context {F:Type}.
Implicit Types (s u : state 64 F) (p q : prog 64).
Lemma for_bound a b w d x sh q m :
 w2n w<=maxList -> @Cost F installed q m ->
 @Cost F installed (DecCall x sh (strlit "decode_bytes_list") [a;b;panLang.Const w;d] q)
    (1+bytes_fees (w2n w)+m).
Proof.
 intros L A s C. rewrite evaluate_unfold;cbn [evaluate_body].
 destruct (OPT_MMAP _ _) as [args|] eqn:G;[|cbn [snd];lia].
 cbn [OPT_MMAP] in G. destruct (eval s a),(eval s b),(eval s d);try discriminate G.
 injection G as V;subst args. rewrite C.
 destruct (lookup_code installed _ _) as [[p [lc ret]]|] eqn:K;[|cbn [snd];lia].
 destruct (clock s=?0);[cbn [snd clock set_locals empty_locals];lia|].
 unfold lookup_code in K. rewrite bytes_code in K. cbn [binding guestFn_decode_bytes_list] in K.
 destruct (_ && _)%bool in K;[|discriminate K].
 assert (H:p=routine guestFn_decode_bytes_list /\ FLOOKUP lc limitName=Some (ValWord w))
   by (injection K as P J R;subst;split;reflexivity).
 destruct H as [-> R]. rewrite fix_clock_evaluate.
 pose proof (limited_bytes _ L (set_locals lc (dec_clock s)) w C R (N.le_refl _)) as B.
 destruct (evaluate (routine _,_)) as [[[| | | |newvalue| | ]|] u] eqn:T;
 cbn [snd clock set_locals dec_clock set_clock] in B;
 try (cbn [clock snd empty_locals set_locals];lia).
 destruct (_ && _)%bool;[|cbn [snd];lia].
 specialize (A (set_var x newvalue (set_locals (locals s) u)) (same_code _ _ _ _ _ T C)).
 destruct (evaluate (q,_));cbn [snd clock set_var set_locals] in A |- *;lia.
Qed.
Lemma constrained_call t f n x sh xs q m :
 @Sound F installed t -> with_limits t f xs=Some n -> @Cost F installed q m ->
 @Cost F installed (DecCall x sh f xs q) (1+n+m).
Proof.
 intros S A B. unfold with_limits in A. destruct (limit_bill _ _) as [k|] eqn:D;
   [|eapply dec_call_bound;[exact S|exact A|exact B]].
 injection A as A;subst k.
 destruct xs as [|a [|b [|c xs]]];try discriminate D.
 destruct c;try discriminate D. destruct xs as [|d [|e xs]];try discriminate D.
 cbn [limit_bill] in D. destruct (decide _) in D;[subst f|discriminate D].
 destruct (_ <=? _) eqn:T in D;[|discriminate D].
 injection D as D;subst. apply for_bound;[apply N.leb_le;assumption|assumption].
Qed.
End Limits.
