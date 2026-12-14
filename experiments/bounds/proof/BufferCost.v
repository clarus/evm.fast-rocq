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
Definition literal (e:exp 64) : option (word 64) :=
 match e with panLang.Const w => Some w
 | Panop Mul [panLang.Const a;panLang.Const b] => Some (word_mul a b)
 | _ => None end.
Definition bytes (e:exp 64) :=
 match literal e with
 | Some w => if w2n w+32 <? 2^64 then Some (w2n w) else None
 | _ => None end.
Definition buffers f (xs:list (exp 64)) :=
 match xs with
 | [_;n] => if decide (f=strlit "memzero") then bytes n else None
 | [_;_;n] => if decide (f=strlit "memcpy") then bytes n else None
 | _ => None end.
Local Opaque installed.
Section Price.
Context {F : Type}.
Lemma literal_ok e w : literal e=Some w -> forall s:state 64 F, eval s e=Some (ValWord w).
Proof.
 destruct e;try discriminate;[intros H;injection H as H;subst;reflexivity|].
 destruct p. destruct l as [|a l];[discriminate|]. destruct a; try discriminate.
 destruct l as [|b l];[discriminate|]. destruct b;try discriminate.
 destruct l;[|discriminate]. intro H;injection H as H;subst;reflexivity.
Qed.
Lemma known e n : bytes e=Some n -> n+32<2^64 /\
 forall s:state 64 F, eval s e=Some (ValWord (n2w n)).
Proof.
 unfold bytes. destruct (literal e) as [w|] eqn:E;[|discriminate].
 destruct (_ <? _) eqn:T;[|discriminate]. intro H;injection H as H;subst.
 split;[apply N.ltb_lt;exact T|]. rewrite n2w_w2n;apply literal_ok;assumption.
Qed.
Lemma buffer_sound f xs n : buffers f xs=Some n ->
 @Cost F installed (Call (Some (None,None)) f xs) (1+n).
Proof.
 destruct xs as [|a [|b [|d [|e xs]]]];[intro Y;discriminate Y|intro Y;discriminate Y| | |intro Y;discriminate Y].
 - cbn [buffers]. destruct (decide _);[subst f|intro Y;discriminate Y].
   intro H. destruct (known _ _ H) as [B D]. apply unit_call.
   intros s vs q lc ret C G L. cbn [OPT_MMAP] in G. rewrite D in G.
   destruct (eval s a);[|discriminate G]. injection G as V; subst vs.
   unfold lookup_code in L. rewrite zero_binding in L. cbn [binding guestFn_memzero] in L.
   destruct (_ && _)%bool in L;[|discriminate L]. injection L as J K R;subst q lc ret.
   match goal with |- context[evaluate (_,?v)] => apply (@zero_linear F v n) end; [reflexivity|exact B].
 - cbn [buffers]. destruct (decide _);[subst f|intro Y;discriminate Y].
   intro H. destruct (known _ _ H) as [B D]. apply unit_call.
   intros s vs q lc ret C G L. cbn [OPT_MMAP] in G. rewrite D in G.
   destruct (eval s a),(eval s b);try discriminate G. injection G as V; subst vs.
   unfold lookup_code in L. rewrite copy_binding in L. cbn [binding guestFn_memcpy] in L.
   destruct (_ && _)%bool in L;[|discriminate L]. injection L as J K R;subst q lc ret.
   match goal with |- context[evaluate (_,?v)] => apply (@copy_linear F v n) end; [reflexivity|exact B].
Qed.
End Price.
