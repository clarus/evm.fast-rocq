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
From Candidate Require Import BeforeMain.
Local Opaque installed.
Section Small.
Context {F : Type}.
Theorem short n : n<136 ->
 @Under F lim n installed (routine guestFn_keccak256) (201+(137+((1+n)+76))).
Proof.
 intros D. cbn [routine guestFn_keccak256 body].
 apply under_dec;[discriminate|]. apply under_seq.
 - apply (zero_call _ 200);lia.
 - apply call_keeps.
 - apply no_chunk;[assumption|].
   apply skip_before.
   + apply (zero_call _ 136);lia.
   + apply call_keeps.
   + apply skip_after.
     * apply copy_var;lia.
     * apply (infer_sound _ atable_ok). vm_compute;reflexivity.
Qed.
Theorem hash_literal a d w : w2n w<136 ->
 @Cost F installed (Call (Some (None,None)) keccak [a;panLang.Const w;d])
    (1+(201+(137+((1+w2n w)+76)))).
Proof.
 intros B. apply unit_call. intros s vs q lc ret C G L.
 cbn [OPT_MMAP] in G. destruct (eval s a), (eval s d);try discriminate G.
 injection G as V; subst vs.
 unfold lookup_code in L. rewrite hash_code in L.
 cbn [binding guestFn_keccak256] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as A D R;subst q lc ret.
 match goal with |- context[evaluate (_,?v)] =>
   apply (short _ B v C)
 end. reflexivity.
Qed.
End Small.
Definition hash_price f (xs:list (exp 64)) :=
 match xs with
 | [_;panLang.Const w;_] =>
    if decide (f=keccak) then if w2n w <? 136 then Some (1+(201+(137+((1+w2n w)+76)))) else None
    else None
 | _ => None end.
Theorem special {F} f xs b : hash_price f xs=Some b ->
 @Cost F installed (Call (Some (None,None)) f xs) b.
Proof.
 destruct xs as [|a [|c xs]];[intro H;discriminate H|intro H;discriminate H|].
 destruct c;try (intro H;discriminate H).
 destruct xs as [|d [|e xs]];[intro H;discriminate H| |intro H;discriminate H].
 cbn [hash_price]. destruct (decide _);[subst f|intro H;discriminate H].
 destruct (_ <? _) eqn:T;[|intro H;discriminate H].
 intro H;injection H as H;subst. apply hash_literal,N.ltb_lt;assumption.
Qed.
