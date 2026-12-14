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
Definition check := strlit "ssz_check_offsets".
Definition offsets_bill f (xs:list (exp 64)) :=
 match xs with
 | [_;panLang.Const w;_;_] => if decide (f=check) then
    if w2n w <? 2^63 then Some (1+(w2n w*(1+2)+1)) else None else None
 | _ => None end.
Lemma div_code : FLOOKUP installed (strlit "udivmod")=binding guestFn_udivmod.
Proof. exact (eq_refl (binding guestFn_udivmod) <: FLOOKUP installed (strlit "udivmod")=binding guestFn_udivmod). Qed.
Local Opaque installed.
Section Price.
Context {F : Type}.
Theorem offsets_literal a w d e : w2n w<2^63 ->
 @Cost F installed (Call (Some (None,None)) check [a;panLang.Const w;d;e])
    (1+(w2n w*(1+2)+1)).
Proof.
 intros B. apply unit_call. intros s vs q lc ret C G L.
 cbn [OPT_MMAP] in G. destruct (eval s a), (eval s d),(eval s e);try discriminate G.
 injection G as V; subst vs.
 unfold lookup_code in L. unfold check in L. rewrite offset_installed in L.
 cbn [binding guestFn_ssz_check_offsets] in L.
 destruct (_ && _)%bool in L;[|discriminate L].
 injection L as A D R;subst q lc ret.
 match goal with |- context[evaluate (_,?v)] =>
   apply (offsets _ B v w C)
 end;reflexivity.
Qed.
Lemma known_offsets f xs b : offsets_bill f xs=Some b ->
 @Cost F installed (Call (Some (None,None)) f xs) b.
Proof.
 destruct xs as [|a [|c xs]];[intro H;discriminate H|intro H;discriminate H|].
 destruct c;try (intro H;discriminate H).
 destruct xs as [|d [|e [|z xs]]];[intro H;discriminate H|intro H;discriminate H| |intro H;discriminate H].
 cbn [offsets_bill]. destruct (decide _);[subst f|intro H;discriminate H].
 destruct (_ <? _) eqn:T;[|intro H;discriminate H].
 intro H;injection H as H;subst. apply offsets_literal,N.ltb_lt;assumption.
Qed.
Lemma initialized x w p b : @Under F x (w2n w) installed p b ->
 @Cost F installed (Dec x One (panLang.Const w) p) b.
Proof.
 intros A s H. rewrite evaluate_unfold;cbn [evaluate_body eval].
 destruct (bool_decide _);[|cbn [snd];lia].
 match goal with |- context[evaluate (p,?u)] =>
   assert (I : number x u = w2n w) by (unfold number;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;
    destruct (decide (x=x));[reflexivity|contradiction]);
   specialize (A u H ltac:(lia)); destruct (evaluate (p,u))
 end. exact A.
Qed.
Lemma loop_div (q:prog 64) : motion MinusOne ix q=Some true -> @Cost F installed q 0 ->
 @Under F ix (w2n (n2w 64:word 64)) installed (While (Cmp Less (panLang.Const (n2w 0)) (Var Local ix)) q) 64.
Proof.
 intros M A s C T.
 set (e:=Cmp Less (panLang.Const (n2w 0)) (Var Local ix):exp 64).
 assert (G: exists b, counts e q s=Some b /\ b<=64).
 { unfold counts,e,plan,Credits.choose,steps;cbn beta iota. rewrite M. cbn [credit].
   unfold end_index,fixed,value. cbn [eval ValWord]. unfold number in T.
   change (w2n (n2w 64:word 64)) with 64 in T.
   destruct (FLOOKUP _ _) as [[[w]| | ]|];eexists;(split;[reflexivity|try (change (0<=64);lia)]).
   cbn [ValWord]. change (index true w-9223372036854775808<=64).
   unfold index. rewrite (proj2 (N.leb_gt _ _)) by lia;lia. }
 destruct G as (b&D&L).
 pose proof (counted _ _ _ _ _ counting A s b C D) as H. fold e. lia.
Qed.
Lemma divider : @Cost F installed (routine guestFn_udivmod) 65.
Proof.
 cbn [routine guestFn_udivmod body]. change 65 with (1+(0+(64+0))).
 apply compose.
 - apply (Source.choose _ _ _ _ 1 0);[apply (unit_call installed _ _ 0); intros s vs q lc ret C G L;rewrite (trap_lookup _ _ _ _ L);exact (charge_sound _ _ b_sound (routine guestFn_trap_with) 0 eq_refl (set_locals lc (dec_clock s)) C)|apply zero_cost;exact I].
 - apply compose;[apply (charge_sound installed _ b_sound);reflexivity|].
   apply dec_bound,dec_bound,initialized,after;[apply loop_div;[reflexivity|]|];
   apply (charge_sound installed _ b_sound);reflexivity.
Qed.
End Price.
